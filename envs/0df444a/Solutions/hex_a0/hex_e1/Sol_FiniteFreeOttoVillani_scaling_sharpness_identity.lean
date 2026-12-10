-- Prove2me | solution 1 for FiniteFreeOttoVillani.scaling_sharpness_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:03:43.842369+00:00
-- url     : https://prove2.me/submissions/4696e80e-f1fc-40e8-bffd-31c27380f9e7

theorem solution (R : Int) (hR : 2 ≤ R) :
    R * R - (R - 1) * (R - 1) = 2 * R - 1 ∧ 0 < (R - 1) * (R - 1) := by
  have h1 : R * R - (R - 1) * (R - 1) = 2 * R - 1 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hpos : 0 < (R - 1) * (R - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨h1, hpos⟩
