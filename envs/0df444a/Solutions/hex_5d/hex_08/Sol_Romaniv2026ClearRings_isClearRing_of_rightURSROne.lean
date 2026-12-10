-- Prove2me | solution 1 for Romaniv2026ClearRings.isClearRing_of_rightURSROne
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:12:59.071666+00:00
-- url     : https://prove2.me/submissions/14b74081-db9c-4b2c-a71a-6069f4209811

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (h : RightURSROne R) : IsClearRing R := by
  intro a
  obtain ⟨r, hr, hu⟩ := h a (-1) 0 (-1) (by simp)
  exact ⟨r, a + -1 * r, hr, hu, by noncomm_ring⟩


