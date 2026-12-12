-- Prove2me | solution 1 for QuaternionicChiralZeno.thm15_rank2_internal_rotation_linear_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:56:11.112286+00:00
-- url     : https://prove2.me/submissions/6bb31477-a495-46a5-9952-886ba1843cdd

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_f6.hex_1f.Thm_QuaternionicChiralZeno_thm13_rank2_quadratic_reduction

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy hz k : Int) :
    pauliMooreDet gx gy 0 0 0 hz k =
      32 * gx * gy * (gx * gy * k * k - 2 * gx * gy * (gx + gy) * k
        + 4 * gx * gx * gy * gy - (gx - gy) * (gx - gy) * hz * hz) ∧
    (2 * gx * gy * (gx + gy)) * (2 * gx * gy * (gx + gy))
      - 4 * (gx * gy) * (4 * gx * gx * gy * gy - (gx - gy) * (gx - gy) * hz * hz) =
      4 * gx * gy * (gx - gy) * (gx - gy) * (gx * gy + hz * hz) := by
  refine ⟨?_, by grind⟩
  rw [thm13_rank2_quadratic_reduction]
  grind
