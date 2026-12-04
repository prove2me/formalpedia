-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exact_fixedIncl_fixedToQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:41:44.011758+00:00
-- url     : https://prove2.me/submissions/22c997b7-aee4-437f-b253-26f31d81fd77

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
import Theorems.hex_fc.hex_95.Thm_GroundTheory_PAdicHodge_ACris_mem_imageSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (k : Type*) {B : Type*} (D E : Type*) [Field k] [CommRing B] [Algebra k B] [CommRing D]
  [CommRing E] [Algebra k D] [Algebra D E] [Algebra k E] [IsScalarTower k D E]
variable {k D E}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [Nontrivial B] (φ : B →+* B)
    (hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q) (ι : B →+* E)
    (hι : ∀ q : k, ι (algebraMap k B q) = algebraMap k E q)
    (hker : ∀ x : B, φ x = x → (ι x ∈ (algebraMap D E).range ↔ ∃ q : k, x = algebraMap k B q))
    (hsurj : ∀ z : E, ∃ x : B, φ x = x ∧ ι x - z ∈ (algebraMap D E).range) :
    Function.Injective (fixedIncl φ hφ) ∧
      Function.Exact (fixedIncl φ hφ) (fixedToQuot D φ hφ ι hι) ∧
      Function.Surjective (fixedToQuot D φ hφ ι hι) := by
  refine ⟨fun a b h => (algebraMap k B).injective (congrArg Subtype.val h), fun x => ?_,
    fun z => ?_⟩
  · change Submodule.Quotient.mk (ι (x : B)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, mem_imageSubspace, hker x x.2]
    exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq.symm⟩,
      fun ⟨q, hq⟩ => ⟨q, (congrArg Subtype.val hq).symm⟩⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, hφx, hx⟩ := hsurj z
    refine ⟨⟨x, hφx⟩, ?_⟩
    change Submodule.Quotient.mk (ι x) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq, mem_imageSubspace]
    exact hx
end GroundTheory.PAdicHodge.ACris
