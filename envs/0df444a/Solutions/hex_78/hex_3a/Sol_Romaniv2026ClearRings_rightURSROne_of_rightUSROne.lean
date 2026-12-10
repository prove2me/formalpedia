-- Prove2me | solution 1 for Romaniv2026ClearRings.rightURSROne_of_rightUSROne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:06:57.956135+00:00
-- url     : https://prove2.me/submissions/f899268a-2e8c-4214-a702-5c39ac9d6af7

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (h : RightUSROne R) : RightURSROne R := by
  intro a b x y hab
  obtain ⟨u, hu, hau⟩ := h a b x y hab
  refine ⟨u, ⟨↑hu.unit⁻¹, by simp, ?_⟩, hau⟩
  calc u * ↑hu.unit⁻¹ * u = ↑hu.unit * ↑hu.unit⁻¹ * ↑hu.unit := by rw [hu.unit_spec]
    _ = u := by simp [hu.unit_spec]

