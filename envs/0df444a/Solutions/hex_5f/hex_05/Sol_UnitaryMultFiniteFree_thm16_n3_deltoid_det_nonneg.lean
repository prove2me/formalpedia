-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm16_n3_deltoid_det_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:16:07.770342+00:00
-- url     : https://prove2.me/submissions/3d53ae4d-da0e-4e1a-b825-d796b0599419


theorem solution (dA dB MA MB : Int)
    (hA : 4 * MA ≤ dA) (hB : 4 * MB ≤ dB) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB) :
    36 * (MA * MB) ≤ 9 * (dA * dB) := by
  have h := Int.mul_le_mul hA hB (by omega) (by omega)
  have e : 4 * MA * (4 * MB) = 16 * (MA * MB) := by grind
  have g := Int.mul_nonneg hMA hMB
  rw [e] at h
  omega
