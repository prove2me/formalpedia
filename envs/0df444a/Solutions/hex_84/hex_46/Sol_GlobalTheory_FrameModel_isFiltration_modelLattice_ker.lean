-- Prove2me | solution 1 for GlobalTheory.FrameModel.isFiltration_modelLattice_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:03.174293+00:00
-- url     : https://prove2.me/submissions/822db5cd-d051-419a-87ca-df3dd39675f0

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantPropertyStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrankStatement
import Definitions.hex_d4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspaceStatement
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaledStatement
import Definitions.hex_48.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShiftStatement
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanOfIsLatticeBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_FrameModel_incl_injective
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_FrameModel_mem_freeLattice_iff
import Theorems.hex_d5.hex_91.Thm_GlobalTheory_FrameModel_mem_modelLattice
import Theorems.hex_52.hex_b1.Thm_GlobalTheory_FrameModel_mulVec_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.FrameModel Matrix TensorProduct
open GlobalTheory GlobalTheory.FrameModel
namespace GlobalTheory.FrameModel
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (Λ : Type) [CommRing Λ] [Finite (Λ →+* O)] (α : Λ) (h N : ℕ) (ρ ρ' : Λ → Matrix (Fin h) (Fin h) O) (X : Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C)), (∀ l, X * ρ l = ρ' l * X) → (∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) → (∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔ ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α))) → GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsFiltration (embVal v hv α) (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) := by
  intro C _ v O _ _ hv Λ _ _ α h N ρ ρ' X Φ hX hΦ1 hΦ2
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw c hc hcw => ?_⟩
  · obtain ⟨t, -, rfl⟩ := (mem_modelLattice v hv Φ _ _).1 hw
    exact (mem_freeLattice_iff v hv α Φ hΦ2 _).2 ⟨t, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := (mem_modelLattice v hv Φ _ _).1 hw
    refine (mem_modelLattice v hv Φ _ _).2 ⟨ρ α *ᵥ t, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply] at ht ⊢
      rw [Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero]
    · funext s
      rw [← mulVec_incl, hΦ1]
      rfl
  · obtain ⟨t, rfl⟩ := (mem_freeLattice_iff v hv α Φ hΦ2 _).1 hw
    obtain ⟨t', ht', e⟩ := (mem_modelLattice v hv Φ _ _).1 hcw
    refine (mem_modelLattice v hv Φ _ _).2 ⟨t, ?_, rfl⟩
    have hc' : (c : C) ≠ 0 := fun e => hc (Subtype.ext e)
    have e1 : incl C h t' = (c : C) • incl C h t := by
      apply Φ.injective
      rw [e, map_smul]
      rfl
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at ht' ⊢
    have e2 := congrArg (fun y => X.map (algebraMap O C) *ᵥ y) e1
    simp only [Matrix.mulVec_smul, mulVec_incl, ht', map_zero] at e2
    apply incl_injective v hv
    rw [map_zero]
    exact (smul_eq_zero.1 e2.symm).resolve_left hc'
end GlobalTheory.FrameModel
