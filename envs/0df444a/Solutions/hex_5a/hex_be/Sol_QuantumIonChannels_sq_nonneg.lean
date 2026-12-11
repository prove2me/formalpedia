-- Prove2me | solution 1 for QuantumIonChannels.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:14:07.099974+00:00
-- url     : https://prove2.me/submissions/d463db96-1df1-443e-a159-0c27076cfbb6

theorem solution (x : Int) : x * x ≥ 0 := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
