-- Prove2me | solution 1 for WeakCosmicCensorship.jac34_linear
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:55:12.342539+00:00
-- url     : https://prove2.me/submissions/4d1f4105-5520-4af7-bf73-5ab1a488c1fe

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The Jacobian of a linear embedding is the embedding itself. -/
theorem solution (M : Coords3 →L[ℝ] Coords) (x : Coords3) (A : Fin 4) (a : Fin 3) :
    jac34 (⇑M) x A a = M (dir3 a) A := by
  have hjac : ∀ (A : Fin 4) (c : Fin 3), jac34 (⇑M) x A c = M (dir3 c) A := by
    intro A c
    have hM : fderiv ℝ (⇑M) x = M := (ContinuousLinearMap.hasFDerivAt M).fderiv
    simp only [jac34, pd3, Matrix.of_apply]
    rw [fderiv_apply (M.differentiableAt) A, hM]
    rfl
  exact hjac A a
