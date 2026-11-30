-- Prove2me | solution 1 for GlobalTheory.FrameModel.finrank_add_finrank_map_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:02.302053+00:00
-- url     : https://prove2.me/submissions/65f5bfb8-941b-42d8-8e2d-6413d16ba6e6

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
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_FrameModel_eq_zero_of_apply_eq_zero
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_FrameModel_exists_eig_apply_eq
import Theorems.hex_1a.hex_26.Thm_GlobalTheory_FrameModel_mem_eig_iff_support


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
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ (Λ : Type) [CommRing Λ] (h N : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C)) (b : (Fin h → C) →ₗ[C] (Fin h → C)) (F : (Λ →+* O) → Submodule C (Fin N → C)), (∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) → (∀ y, b y = 0 ↔ ∀ s, Φ y s ∈ F s) → ∀ s, Module.finrank C (F s) + Module.finrank C ((eig C ρ s).map b) = N := by
  intro C _ v O _ _ hv Λ _ h N ρ Φ b F hΦ hb s
  let π : eig C ρ s →ₗ[C] (Fin N → C) :=
    ((LinearMap.proj s : ((Λ →+* O) → Fin N → C) →ₗ[C] _) ∘ₗ Φ.toLinearMap) ∘ₗ (eig C ρ s).subtype
  have hπ : Function.Bijective π := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact Subtype.ext (eq_zero_of_apply_eq_zero v hv ρ Φ hΦ s x x.2 hx)
    · intro w
      obtain ⟨x, hx, e⟩ := exists_eig_apply_eq v hv ρ Φ hΦ s w
      exact ⟨⟨x, hx⟩, e⟩
  let e := LinearEquiv.ofBijective π hπ
  have h1 := LinearMap.finrank_range_add_finrank_ker (b ∘ₗ (eig C ρ s).subtype)
  have h2 : Module.finrank C (eig C ρ s) = N := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have h3 : LinearMap.range (b ∘ₗ (eig C ρ s).subtype) = (eig C ρ s).map b := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h4 : LinearMap.ker (b ∘ₗ (eig C ρ s).subtype) = (F s).comap e.toLinearMap := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    show b x = 0 ↔ Φ x s ∈ F s
    rw [hb]
    refine ⟨fun H => H s, fun H σ => ?_⟩
    by_cases hσ : σ = s
    · rwa [hσ]
    · rw [(mem_eig_iff_support v hv ρ Φ hΦ s x).1 x.2 σ hσ]
      exact zero_mem _
  have h5 : Module.finrank C ((F s).comap e.toLinearMap) = Module.finrank C (F s) := by
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  rw [h2, h3, h4, h5] at h1
  omega
end GlobalTheory.FrameModel
