-- trureturing-ref: 4aa080f19f334eea08199fcc67c7117cbf6fd7d9
import Target
import D5.S3.Arith.GreedyFibonacciAverageClosedForm

private theorem nextVal_eq (L : List ℕ) (n : ℕ) :
    GreedyFibonacciAverageTarget.nextVal L n =
      D5.S3.Arith.GreedyFibonacciAverageClosedForm.nextVal L n := by
  rfl

private theorem hist_eq (n : ℕ) :
    GreedyFibonacciAverageTarget.hist n =
      D5.S3.Arith.GreedyFibonacciAverageClosedForm.hist n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change GreedyFibonacciAverageTarget.hist n ++
          [GreedyFibonacciAverageTarget.nextVal (GreedyFibonacciAverageTarget.hist n) (n + 1)] =
        D5.S3.Arith.GreedyFibonacciAverageClosedForm.hist n ++
          [D5.S3.Arith.GreedyFibonacciAverageClosedForm.nextVal
            (D5.S3.Arith.GreedyFibonacciAverageClosedForm.hist n) (n + 1)]
      rw [ih, nextVal_eq]

private theorem a_eq (n : ℕ) :
    GreedyFibonacciAverageTarget.a n =
      D5.S3.Arith.GreedyFibonacciAverageClosedForm.a n := by
  unfold GreedyFibonacciAverageTarget.a D5.S3.Arith.GreedyFibonacciAverageClosedForm.a
  rw [hist_eq, nextVal_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  simpa only [a_eq n] using
    (D5.S3.Arith.GreedyFibonacciAverageClosedForm.result n hn)
