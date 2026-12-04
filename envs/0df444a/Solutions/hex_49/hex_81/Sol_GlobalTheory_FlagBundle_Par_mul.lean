-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Par.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:21:21.973707+00:00
-- url     : https://prove2.me/submissions/d7c54da6-ff60-4b78-b17b-ca02aa87cbf4

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {k k' : ι → ℕ} {K K' : Type} [Field K] [Field K'] {O O' : Subring K} {g h : Mat m K}
namespace GlobalTheory.FlagBundle
namespace Par
theorem _root_.solution (hg : Par k O g) (hh : Par k O h) : Par k O (g * h) := fun τ => by
  refine ⟨fun i j => ?_, ?_, ?_, fun i j hi hij => ?_⟩
  · rw [Pi.mul_apply, Matrix.mul_apply]
    exact O.sum_mem fun l _ => O.mul_mem ((hg τ).1 i l) ((hh τ).1 l j)
  · rw [Pi.mul_apply, Matrix.det_mul]; exact mul_ne_zero (hg.det_ne τ) (hh.det_ne τ)
  · rw [Pi.mul_apply, Matrix.det_mul, _root_.mul_inv]; exact O.mul_mem (hg τ).2.2.1 (hh τ).2.2.1
  · rw [Pi.mul_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge i l with h | h
    · rw [(hg τ).2.2.2 i l hi h, zero_mul]
    · rw [(hh τ).2.2.2 l j (lt_of_le_of_lt h hi) (lt_of_le_of_lt h hij), mul_zero]
end Par
end GlobalTheory.FlagBundle
