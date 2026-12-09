-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.symmetric_design_schur_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:13:03.419745+00:00
-- url     : https://prove2.me/submissions/fd12be73-ccd3-4a9d-805a-a3ef18bdf9b7

theorem solution (v k lam : Int)
    (hdes : lam * (v - 1) = k * (k - 1)) :
    k * k - (k - lam) = lam * v := by
  have h1 : k * (k - 1) = k * k - k := by rw [Int.mul_sub, Int.mul_one]
  have h2 : lam * (v - 1) = lam * v - lam := by rw [Int.mul_sub, Int.mul_one]
  omega
