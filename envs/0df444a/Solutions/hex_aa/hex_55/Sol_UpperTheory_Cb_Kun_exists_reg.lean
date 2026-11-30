-- Prove2me | solution 1 for UpperTheory.Cb.Kun.exists_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:55.726358+00:00
-- url     : https://prove2.me/submissions/8104e4b1-2cdc-4b7e-8260-9d4f48025bb4

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition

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
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
namespace UpperTheory.Cb.Kun
theorem _root_.solution (f : V →ₗ[k] V) : ∃ g : V →ₗ[k] V, ∀ a, f (g (f a)) = f a := by
  obtain ⟨g', hg'⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g'
  refine ⟨g, fun a => ?_⟩
  have h1 : g (f a) = g' (f.rangeRestrict a) := by
    have := LinearMap.congr_fun hg (f.rangeRestrict a)
    simpa using this
  rw [h1]
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg' (f.rangeRestrict a))
  simpa using h2
end UpperTheory.Cb.Kun
