import Mathlib

/-- `k` is a Fibonacci number. -/
def GreedyFibonacciAverageTarget.IsFib (k : ℕ) : Prop := ∃ m, Nat.fib m = k

instance : DecidablePred GreedyFibonacciAverageTarget.IsFib := fun k =>
  decidable_of_iff ((List.range (k + 2)).any (fun m => Nat.fib m == k) = true)
    (by
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨m, -, hm⟩
        exact ⟨m, hm⟩
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_, hm⟩
        have h := Nat.le_fib_add_one m
        rw [hm] at h
        omega)

/-- After the history `L`, the value `v` is admissible at step `n`: it is positive, unused, and
makes the average of the first `n` terms a Fibonacci number. -/
def GreedyFibonacciAverageTarget.Good (L : List ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ v ∉ L ∧ n ∣ (L.sum + v) ∧ GreedyFibonacciAverageTarget.IsFib ((L.sum + v) / n)

instance (L : List ℕ) (n v : ℕ) : Decidable (GreedyFibonacciAverageTarget.Good L n v) := by
  unfold GreedyFibonacciAverageTarget.Good
  infer_instance

/-- Every step admits some value, so the greedy rule never stalls. -/
theorem GreedyFibonacciAverageTarget.good_exists (L : List ℕ) (n : ℕ) (hn : 0 < n) : ∃ v, GreedyFibonacciAverageTarget.Good L n v := by
  have mem_le_sum : ∀ (K : List ℕ) (x : ℕ), x ∈ K → x ≤ K.sum := by
    intro K
    induction K with
    | nil => intro x hx; cases hx
    | cons b t ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := ih x h
        omega
  set M := L.sum with hM
  have hfib : 2 * M + 1 ≤ Nat.fib (2 * M + 2) := by
    have h := Nat.le_fib_add_one (2 * M + 2)
    omega
  have hbig : 2 * M + 1 ≤ n * Nat.fib (2 * M + 2) :=
    le_trans hfib (Nat.le_mul_of_pos_left _ hn)
  refine ⟨n * Nat.fib (2 * M + 2) - M, ?_, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have : (n * Nat.fib (2 * M + 2) - M) ≤ M := by
      rw [hM]
      exact mem_le_sum L _ hmem
    omega
  · have : M + (n * Nat.fib (2 * M + 2) - M) = n * Nat.fib (2 * M + 2) := by omega
    rw [this]
    exact Dvd.intro _ rfl
  · have he : M + (n * Nat.fib (2 * M + 2) - M) = n * Nat.fib (2 * M + 2) := by omega
    rw [he, Nat.mul_div_cancel_left _ hn]
    exact ⟨2 * M + 2, rfl⟩

/-- The greedy value at step `n` after history `L`. -/
def GreedyFibonacciAverageTarget.nextVal (L : List ℕ) (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.find (GreedyFibonacciAverageTarget.good_exists L n hn) else 0

/-- The first `n` terms of the sequence, in order. -/
def GreedyFibonacciAverageTarget.hist : ℕ → List ℕ
  | 0 => []
  | (n + 1) =>
      GreedyFibonacciAverageTarget.hist n ++ [GreedyFibonacciAverageTarget.nextVal (GreedyFibonacciAverageTarget.hist n) (n + 1)]

/-- The sequence of distinct least positive numbers whose running averages are Fibonacci. -/
def GreedyFibonacciAverageTarget.a (n : ℕ) : ℕ := GreedyFibonacciAverageTarget.nextVal (GreedyFibonacciAverageTarget.hist (n - 1)) n

/-- Fried’s formulas for the even and odd indices starting at ten. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    (n % 2 = 0 → GreedyFibonacciAverageTarget.a n + (n - 1) * Nat.fib (n / 2 + 2) = n * Nat.fib (n / 2 + 3)) ∧
    (n % 2 = 1 → GreedyFibonacciAverageTarget.a n = Nat.fib ((n + 1) / 2 + 2))
