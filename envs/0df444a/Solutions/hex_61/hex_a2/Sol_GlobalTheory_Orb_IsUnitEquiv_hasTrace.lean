-- Prove2me | solution 1 for GlobalTheory.Orb.IsUnitEquiv.hasTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:29.117568+00:00
-- url     : https://prove2.me/submissions/bdb1abb3-05c0-44f8-a6f7-01352ba05366

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_27.hex_0b.Thm_GlobalTheory_Orb_isRepOp_conj
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_OpTrace_IsRepOp_repOp_eq
import Theorems.hex_3e.hex_b8.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_comp
import Theorems.hex_d2.hex_00.Thm_GlobalTheory_OpTrace_IsTraceClass_trace_conj
import Theorems.hex_d2.hex_a2.Thm_GlobalTheory_OpTrace_isTraceClass_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H H' V W : Type} [Group H] [Group H'] [MeasurableSpace H] [MeasurableSpace H']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [CompleteSpace V] [CompleteSpace W]
namespace GlobalTheory.Orb
namespace IsUnitEquiv
theorem _root_.solution {π : H →* (V →L[ℂ] V)} {π' : H →* (W →L[ℂ] W)} (h : IsUnitEquiv π π') {μ : Measure H}
    {f : H → ℂ} {c : ℂ} (ht : HasTrace (repOp π μ f) c) : HasTrace (repOp π' μ f) c := by
  by_cases hT : ∃ T, IsRepOp π μ f T
  · obtain ⟨T, hT⟩ := hT
    obtain ⟨A, hA⟩ := h
    rw [hT.repOp_eq] at ht
    rw [(isRepOp_conj A hA hT).repOp_eq]
    exact ⟨ht.1.comp_comp _ _, (ht.1.trace_conj _).trans ht.2⟩
  · obtain ⟨A, hA⟩ := h.symm
    rw [repOp, dif_neg hT] at ht
    rw [repOp, dif_neg fun ⟨T, h'⟩ => hT ⟨_, isRepOp_conj A hA h'⟩]
    exact ⟨isTraceClass_zero, trace_zero.trans (trace_zero.symm.trans ht.2)⟩
end IsUnitEquiv
end GlobalTheory.Orb
