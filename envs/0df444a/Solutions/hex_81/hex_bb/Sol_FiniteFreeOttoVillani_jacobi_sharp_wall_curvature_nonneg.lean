-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:01:17.839577+00:00
-- url     : https://prove2.me/submissions/b0e90105-006b-4a8a-8c8c-f4ec13619fff

import Theorems.hex_13.hex_07.Thm_FiniteFreeOttoVillani_jacobi_sharp_wall_curvature_identity
import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (p q s c : Int) :
    ((p + q) * (p + q)) * ((s * s) * (c * c))
      ≤ (p * p * (c * c) + q * q * (s * s)) * (s * s + c * c) := by
  have hid := jacobi_sharp_wall_curvature_identity p q s c
  have hsq := sq_nonneg (p * (c * c) - q * (s * s))
  omega
