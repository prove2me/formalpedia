-- Prove2me | solution 1 for QuantumEcology.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:12:52.415981+00:00
-- url     : https://prove2.me/submissions/bdaa333a-fdf8-4a47-a755-400a8e7ceadd

theorem solution (x : Int) : x * x ≥ 0 := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
