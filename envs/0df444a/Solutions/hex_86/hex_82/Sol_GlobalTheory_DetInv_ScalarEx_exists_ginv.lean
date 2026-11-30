-- Prove2me | solution 1 for GlobalTheory.DetInv.ScalarEx.exists_ginv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:18.190214+00:00
-- url     : https://prove2.me/submissions/c3096762-b3ed-4561-9152-c98c0fec11d5

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.ScalarEx
namespace GlobalTheory.DetInv.ScalarEx
theorem _root_.solution {C V : Type} [Field C] [AddCommGroup V] [Module C V] (f : V →ₗ[C] V) :
    ∃ g : V →ₗ[C] V, ∀ z, f (g (f z)) = f z := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨t, ht⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ t, fun z => ?_⟩
  have h1 : t (f z) = f.rangeRestrict z := LinearMap.congr_fun ht (f.rangeRestrict z)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict z))
  rw [LinearMap.comp_apply, h1]
  exact h2
end GlobalTheory.DetInv.ScalarEx
