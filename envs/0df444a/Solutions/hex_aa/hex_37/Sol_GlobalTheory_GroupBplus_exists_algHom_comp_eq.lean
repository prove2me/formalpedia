-- Prove2me | solution 1 for GlobalTheory.GroupBplus.exists_algHom_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:11:46.342038+00:00
-- url     : https://prove2.me/submissions/8620ab49-f58d-4ef7-8867-9b416012a8a5

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GroupBplus
namespace GlobalTheory.GroupBplus
theorem _root_.solution {A K C : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] (f : C →ₐ[A] K) :
    ∃ g : C →ₐ[A] A, (Algebra.ofId A K).comp g = f := by
  have h : ∀ c, f c ∈ (⊥ : Subalgebra A K) := fun c => by
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((Algebra.IsIntegral.isIntegral (R := A) c).map f)
    exact Algebra.mem_bot.2 ⟨a, ha⟩
  let e := Algebra.botEquivOfInjective (IsFractionRing.injective A K)
  refine ⟨e.toAlgHom.comp (f.codRestrict ⊥ h), ?_⟩
  ext c
  have h1 := congrArg Subtype.val (e.symm.commutes (e (f.codRestrict ⊥ h c)))
  rw [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at h1
  exact h1.symm
end GlobalTheory.GroupBplus
