-- Prove2me | solution 1 for Romaniv2026ClearRings.zmod2_not_rightUSROne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:07:50.848088+00:00
-- url     : https://prove2.me/submissions/c7dad965-fa2a-4fc1-ba39-11ecf635e2f8

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution : ¬ RightUSROne (ZMod 2) := by
  intro h
  obtain ⟨u, hu, hu2⟩ := h 1 1 1 0 (by decide)
  revert u
  decide

