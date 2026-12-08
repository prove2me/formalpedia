-- Prove2me | solution 1 for Sabau2026.det_W0
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:21.588156+00:00
-- url     : https://prove2.me/submissions/a8ce678d-10c9-4044-9efa-8cdb7b079bd5

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution : W0.det = -404681 / 4000 := by
  rw [Matrix.det_fin_three]
  simp [W0]
  norm_num


