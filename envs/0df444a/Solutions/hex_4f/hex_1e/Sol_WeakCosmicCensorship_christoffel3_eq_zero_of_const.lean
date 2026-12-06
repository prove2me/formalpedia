-- Prove2me | solution 1 for WeakCosmicCensorship.christoffel3_eq_zero_of_const
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:52:04.141489+00:00
-- url     : https://prove2.me/submissions/9e586c2b-ac13-47a2-81af-9d2de3a2497d

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant slice metric has vanishing Christoffel symbols. -/
theorem solution (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) (x : Coords3) :
    christoffel3 (fun _ => H) a b c x = 0 := by
  simp [christoffel3, pd3]
