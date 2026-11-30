-- Prove2me | solution 1 for GlobalTheory.FN.germ_ringHom_and_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:44:15.216887+00:00
-- url     : https://prove2.me/submissions/2cfbfb78-87c9-4730-85f7-7f23b7b4aa93

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory
namespace GlobalTheory
namespace FN
theorem _root_.solution : (∃ A : (ℍ → ℂ) →+* Mero, ∀ f, A f = germ f) ∧ (∀ f : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ↔ DifferentiableOn ℂ (up f) Hs) ∧ (∀ a b : ℂ → ℂ, (∀ z ∈ Hs, a z = b z) → (a : Mero) = (b : Mero)) ∧ (∀ a : ℂ → ℂ, germ (fun τ : ℍ => a τ) = (a : Mero)) ∧ ∀ τ : ℍ, (τ : ℂ) ∈ Hs := by
  refine ⟨⟨(Filter.Germ.coeRingHom _).comp (Pi.ringHom fun z => Pi.evalRingHom (fun _ : ℍ => ℂ) (UpperHalfPlane.ofComplex z)), fun f => rfl⟩, fun f => ?_, ?_, ?_, fun τ => τ.2⟩
  · exact UpperHalfPlane.mdifferentiable_iff
  · intro a b h
    rw [Filter.Germ.coe_eq]
    filter_upwards [Filter.self_mem_codiscreteWithin Hs] with z hz using h z hz
  · intro a
    unfold germ up
    rw [Filter.Germ.coe_eq]
    filter_upwards [Filter.self_mem_codiscreteWithin Hs] with z hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
end FN
end GlobalTheory
