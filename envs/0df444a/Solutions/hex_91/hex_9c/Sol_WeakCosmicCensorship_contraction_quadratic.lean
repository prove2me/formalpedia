-- Prove2me | solution 1 for WeakCosmicCensorship.contraction_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:23:25.837871+00:00
-- url     : https://prove2.me/submissions/9cede3e2-021a-4067-b414-e723a2c0059d

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The quadratic contraction of two symmetric spatial tensors. -/
theorem solution (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  simp only [tr3, kNormSq3, Fin.sum_univ_three]
  simp only [hk 1 0, hk 2 0, hk 2 1, hg 1 0, hg 2 0, hg 2 1]
  ring

