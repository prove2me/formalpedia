-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:06:00.436913+00:00
-- url     : https://prove2.me/submissions/8a1a1066-7201-4039-98ce-68f99722c59c

theorem solution (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega
