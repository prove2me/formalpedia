-- Prove2me | solution 1 for WeakCosmicCensorship.christoffel_eq_zero_of_const
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:52:05.839791+00:00
-- url     : https://prove2.me/submissions/a73b77b2-2011-46f3-983b-d763183dba1a

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant spacetime metric has vanishing Christoffel symbols. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coords) :
    christoffel (fun _ => G) a b c x = 0 := by
  simp [christoffel, pd]
