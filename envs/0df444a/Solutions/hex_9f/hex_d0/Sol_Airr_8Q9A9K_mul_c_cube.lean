-- Prove2me | solution 1 for Airr_8Q9A9K.mul_c_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:22:17.420811+00:00
-- url     : https://prove2.me/submissions/202f596b-0362-47ec-aa8c-604311a5a333

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_c3.hex_ac.Thm_Airr_8Q9A9K_mul_c_sq

open Airr_8Q9A9K

theorem solution (c u : Int) : (c * u) ^ 3 = (c * c * c) * (u * u * u) := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_one, mul_c_sq c u]
  rw [Int.mul_assoc, ← Int.mul_assoc (u * u) c u, Int.mul_comm (u * u) c, Int.mul_assoc c (u * u) u]
  rw [← Int.mul_assoc (c * c) c (u * u * u)]
