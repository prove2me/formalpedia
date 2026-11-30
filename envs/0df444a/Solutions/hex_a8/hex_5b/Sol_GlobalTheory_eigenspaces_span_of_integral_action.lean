-- Prove2me | solution 1 for GlobalTheory.eigenspaces_span_of_integral_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:25:52.509073+00:00
-- url     : https://prove2.me/submissions/eba249b8-2e74-4073-bad7-51403c74511a

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ac.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfJointEigenvalueStatement
import Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingSemisimpleEigenspacesSpanStatement
import Definitions.hex_d0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilateStatement
import Definitions.hex_fa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableAnnihilatingPolyStatement
import Definitions.hex_a8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicCompleteStatement
import Definitions.hex_3a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTop
import Theorems.hex_d9.hex_81.Thm_GlobalTheory_T_commuting_semisimple_eigenspaces_span
import Theorems.hex_d2.hex_1f.Thm_GlobalTheory_T_exists_ring_hom_of_joint_eigenvalue
import Theorems.hex_63.hex_2b.Thm_GlobalTheory_T_exists_separable_annihilating_poly
import Theorems.hex_18.hex_1f.Thm_GlobalTheory_T_padic_ring_hom_unique_adic_complete
import Theorems.hex_74.hex_50.Thm_GlobalTheory_T_scalar_rep_commute_and_annihilate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (⨆ σ : Λ →+* O, eig C (⇑ρ) σ) = ⊤ := by
  intro p _ C _ _ _ v O _ _ _ _ hv Λ _ _ _ _ _ _ h ρ
  have hscal : ∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = padicToO p O c • (1 : Matrix (Fin h) (Fin h) O) :=
    fun c => (GlobalTheory.T.padic_ring_hom_unique_adic_complete p O).2 h (ρ.comp (algebraMap ℤ_[p] Λ)) c
  have hkill := GlobalTheory.T.scalar_rep_commute_and_annihilate C O Λ h ℤ_[p] (padicToO p O) ρ hscal
  have hdiag := GlobalTheory.T.commuting_semisimple_eigenspaces_span C (Fin h → C) Λ
    (fun a => Matrix.toLin' ((ρ a).map (algebraMap O C))) hkill.1 (fun a => by
      obtain ⟨f, hf, hsep⟩ := GlobalTheory.T.exists_separable_annihilating_poly p C ((algebraMap O C).comp (padicToO p O)) Λ a
      exact ⟨f.map ((algebraMap O C).comp (padicToO p O)), hsep, hkill.2 a f hf⟩)
  refine eq_top_iff.2 (hdiag ▸ iSup_le fun χ => ?_)
  by_cases hne : (⨅ a : Λ, Module.End.eigenspace (Matrix.toLin' ((ρ a).map (algebraMap O C))) (χ a)) = ⊥
  · rw [hne]; exact bot_le
  · obtain ⟨σ, hσ⟩ := GlobalTheory.T.exists_ring_hom_of_joint_eigenvalue C v O Λ h hv ρ χ hne
    have hχ : χ = fun a => algebraMap O C (σ a) := funext fun a => (hσ a).symm
    subst hχ
    exact le_iSup_of_le σ le_rfl
end GlobalTheory
