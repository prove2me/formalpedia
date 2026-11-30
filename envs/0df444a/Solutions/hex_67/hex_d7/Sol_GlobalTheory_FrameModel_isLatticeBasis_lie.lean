-- Prove2me | solution 1 for GlobalTheory.FrameModel.isLatticeBasis_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:06.096127+00:00
-- url     : https://prove2.me/submissions/8d00ba03-3997-427c-9e14-6d1ff7295c6d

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
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_FrameModel_exists_eig_apply_eq
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_FrameModel_incl_injective
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_FrameModel_mem_eig_iff
import Theorems.hex_1a.hex_26.Thm_GlobalTheory_FrameModel_mem_eig_iff_support
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_FrameModel_mem_freeLattice_iff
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
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (Λ : Type) [CommRing Λ] [Finite (Λ →+* O)] (α : Λ) (h N : ℕ) (ρ ρ' : Λ → Matrix (Fin h) (Fin h) O) (X : Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C)), (∀ l, X * ρ l = ρ' l * X) → (∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) → (∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔ ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α))) → (∀ y : Fin h → C, (Matrix.toLin' (X.map (algebraMap O C))) y = 0 ↔ ∀ s, Φ y s ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) s) → ∀ [DecidableEq (Λ →+* O)] (τ : Λ →+* O) (n : ℕ) (y : Fin n → eig C ρ τ), IsBasisOf C ((LinearMap.range (Matrix.toLin' X) ⊓ ⨅ l : Λ, Module.End.eigenspace (Matrix.toLin' (ρ' l)) (τ l)).map (incl C h)) (fun i => (Matrix.toLin' (X.map (algebraMap O C))) (y i)) → GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsLatticeBasis v (fun i => (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) τ).mkQ (Φ (y i) τ)) (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenSub (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.lie (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice (embVal v hv α) N) (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X)))) τ) := by
  intro C _ v O _ _ hv Λ _ _ α h N ρ ρ' X Φ hX hΦ1 hΦ2 hker _ τ n y hy
  set F := GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X))) with hF
  set b := Matrix.toLin' (X.map (algebraMap O C)) with hb
  have hsup := mem_eig_iff_support v hv ρ Φ hΦ1 τ
  let π : (Fin h → C) →ₗ[C] ((Fin N → C) ⧸ F τ) :=
    (F τ).mkQ ∘ₗ (LinearMap.proj τ : ((Λ →+* O) → Fin N → C) →ₗ[C] _) ∘ₗ Φ.toLinearMap
  have hπ : ∀ x, π x = (F τ).mkQ (Φ x τ) := fun _ => rfl
  have hk : ∀ x ∈ eig C ρ τ, (b x = 0 ↔ π x = 0) := by
    intro x hx
    rw [hker, hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun H => H τ, fun H σ => ?_⟩
    by_cases hσ : σ = τ
    · rwa [hσ]
    · rw [(hsup x).1 hx σ hσ]
      exact zero_mem _
  have hmem : ∀ x ∈ eig C ρ τ, (π x ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenSub (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.lie
      (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice (embVal v hv α) N)
      (modelLattice v Φ (LinearMap.ker (Matrix.toLin' X)))) τ ↔
      ∃ t : Fin h → O, b (incl C h t) = b x) := by
    intro x hx
    have key : ∀ t : Fin h → O, b (incl C h t) = b x ↔
        ∀ s, (F s).mkQ (Φ (incl C h t) s) =
          (Pi.single τ (π x) : ∀ s, (Fin N → C) ⧸ F s) s := by
      intro t
      rw [← sub_eq_zero, ← map_sub, hker]
      refine forall_congr' fun s => ?_
      rw [map_sub, Pi.sub_apply]
      by_cases hs : s = τ
      · subst hs
        rw [Pi.single_eq_same, hπ, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
      · rw [Pi.single_eq_of_ne hs, (hsup x).1 hx s hs, sub_zero, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
    unfold GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenSub GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.lie
    rw [Submodule.mem_comap, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨t, rfl⟩ := (mem_freeLattice_iff v hv α Φ hΦ2 _).1 hw
      exact ⟨t, (key t).2 fun s => congrFun e s⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, (mem_freeLattice_iff v hv α Φ hΦ2 _).2 ⟨t, rfl⟩, funext ((key t).1 ht)⟩
  have hlie : ∀ x ∈ eig C ρ τ, ((∃ t : Fin h → O, b (incl C h t) = b x) ↔
      b x ∈ Submodule.span O (Set.range fun i => b (y i))) := by
    intro x hx
    rw [hy.2, Submodule.mem_map]
    constructor
    · rintro ⟨t, ht⟩
      have ht' : incl C h (X *ᵥ t) = b x := by rw [← ht, hb, Matrix.toLin'_apply, mulVec_incl]
      refine ⟨X *ᵥ t, ⟨⟨t, rfl⟩, ?_⟩, ht'⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      intro l
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      apply incl_injective v hv
      rw [← mulVec_incl, map_smul, ht', hb, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        ← Matrix.map_mul, ← hX, Matrix.map_mul, ← Matrix.mulVec_mulVec,
        (mem_eig_iff ρ τ x).1 hx l, Matrix.mulVec_smul, algebraMap_smul]
    · rintro ⟨_, ⟨⟨t, rfl⟩, -⟩, ht⟩
      exact ⟨t, by rw [← ht, hb, Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_incl]⟩
  have hsum : ∀ g : Fin n → C, ∑ i, g i • (y i : Fin h → C) ∈ eig C ρ τ := fun g =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (y i).2
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.1 hy.1 g ?_
    have := (hk _ (hsum g)).2 (by rw [map_sum]; simp only [map_smul]; exact hg)
    rw [map_sum] at this
    simpa only [map_smul] using this
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hmem _ (y i).2).2 ((hlie _ (y i).2).2 (Submodule.subset_span ⟨i, rfl⟩))
    · intro q hq
      obtain ⟨w, rfl⟩ := (F τ).mkQ_surjective q
      obtain ⟨x, hx, rfl⟩ := exists_eig_apply_eq v hv ρ Φ hΦ1 τ w
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun O).1
        ((hlie x hx).1 ((hmem x hx).1 hq))
      have h0 := (hk _ (sub_mem hx (hsum fun i => algebraMap O C (g i)))).1 (by
        rw [map_sub, map_sum, ← hg, sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, algebraMap_smul])
      rw [map_sub, map_sum, sub_eq_zero] at h0
      rw [← hπ, h0]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (⟨algebraMap O C (g i),
        (Valuation.mem_valuationSubring_iff _ _).2 (hv.map_le_one _)⟩ : v.valuationSubring)
        (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.FrameModel
