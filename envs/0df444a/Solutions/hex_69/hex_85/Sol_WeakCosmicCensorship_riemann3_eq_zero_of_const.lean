-- Prove2me | solution 1 for WeakCosmicCensorship.riemann3_eq_zero_of_const
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:52:04.980733+00:00
-- url     : https://prove2.me/submissions/e31da2c3-4f2c-47ca-89e2-aef6ba3cf527

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant slice metric is flat: the Riemann tensor vanishes. -/
theorem solution (H : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : Fin 3) (x : Coords3) :
    riemann3 (fun _ => H) a b c d x = 0 := by
  have hzero : ∀ i j k : Fin 3,
      christoffel3 (fun _ : Coords3 => H) i j k = fun _ => 0 := by
    intro i j k
    funext y
    simp [christoffel3, pd3]
  simp [riemann3, hzero, pd3]
