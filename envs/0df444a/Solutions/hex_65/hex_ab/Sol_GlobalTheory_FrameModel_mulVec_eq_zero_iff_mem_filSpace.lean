-- Prove2me | solution 1 for GlobalTheory.FrameModel.mulVec_eq_zero_iff_mem_filSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:38:42.242936+00:00
-- url     : https://prove2.me/submissions/7424ce13-ede4-4a75-9a76-7a1d0089e08b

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
import Theorems.hex_e4.hex_cd.Thm_GlobalTheory_FrameModel_exists_smul_eq_incl
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_FrameModel_incl_injective
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_FrameModel_mem_freeLattice_iff
import Theorems.hex_d5.hex_91.Thm_GlobalTheory_FrameModel_mem_modelLattice
import Theorems.hex_52.hex_b1.Thm_GlobalTheory_FrameModel_mulVec_incl
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_72.hex_41.Thm_GlobalTheory_T_mem_filtration_of_components_mem_eigenSpan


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
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (Λ : Type) [CommRing Λ] [Finite (Λ →+* O)] (α : Λ) (h N : ℕ) (ρ ρ' : Λ → Matrix (Fin h) (Fin h) O) (X : Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C)), (∀ l, X * ρ l = ρ' l * X) → (∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) → (∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔ ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α))) → Function.Injective (embVal v hv α) → GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsFiltration (embVal v hv α) (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) → ∀ y : Fin h → C, (Matrix.toLin' (X.map (algebraMap O C))) y = 0 ↔ ∀ s, Φ y s ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) s := by
  intro C _ v O _ _ hv Λ _ _ α h N ρ ρ' X Φ hX hΦ1 hΦ2 hinj hfilt y
  classical
  letI : Fintype (Λ →+* O) := Fintype.ofFinite _
  obtain ⟨o, t, ho, ht⟩ := exists_smul_eq_incl v hv y
  have hb : X.map (algebraMap O C) *ᵥ y = 0 ↔ t ∈ LinearMap.ker (Matrix.toLin' X) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← (incl_injective v hv h).eq_iff, ← mulVec_incl, ht,
      map_zero, Matrix.mulVec_smul, smul_eq_zero]
    exact ⟨Or.inr, fun e => e.resolve_left ho⟩
  have hs : ∀ s, Φ (incl C h t) s = algebraMap O C o • Φ y s := fun s => by
    rw [ht, map_smul, Pi.smul_apply]
  rw [Matrix.toLin'_apply, hb]
  constructor
  · intro htk s
    rw [← Submodule.smul_mem_iff _ ho, ← hs]
    exact Submodule.subset_span ⟨_, (mem_modelLattice v hv Φ _ _).2 ⟨t, htk, rfl⟩, rfl⟩
  · intro hy
    have := GlobalTheory.T.mem_filtration_of_components_mem_eigenSpan C v (Λ →+* O) (embVal v hv α) N _ hinj hfilt (Φ (incl C h t))
      ((mem_freeLattice_iff v hv α Φ hΦ2 _).2 ⟨t, rfl⟩)
      (fun s => by rw [hs]; exact Submodule.smul_mem _ _ (hy s))
    obtain ⟨t', ht', e⟩ := (mem_modelLattice v hv Φ _ _).1 this
    rwa [← incl_injective v hv h (Φ.injective e)]
end GlobalTheory.FrameModel
