-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.MetricOrth.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:57.529787+00:00
-- url     : https://prove2.me/submissions/34fc164b-298e-4ddc-a66c-f43370110c76

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_9f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieMetricStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_80.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsOrthogonalLieMetric
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.MetricOrth
namespace GlobalTheory.CompanionTheory.Ar.MetricOrth
theorem _root_.solution (E : Type) [Field E] [NumberField E] :
    ∃ (Ix : Type) (_ : Fintype Ix) (α : Ix → 𝓞 E) (d : (𝓞 E →+* ℂ) → Ix → ℂ) (m : Ix → ℤ),
      (∀ τ : 𝓞 E →+* ℂ, ∑ a, d τ a * τ (α a) = 1) ∧
      (∀ σ τ : 𝓞 E →+* ℂ, σ ≠ τ → ∑ a, d τ a * σ (α a) = 0) ∧
      (∀ (τ : 𝓞 E →+* ℂ) a, starRingEnd ℂ (d τ a) = d ((starRingEnd ℂ).comp τ) a) ∧
      (∑ a, m a • α a = 1) ∧ ∀ a, ∑ τ, d τ a = m a := by
  classical
  let Ix := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b := RingOfIntegers.basis E
  let T := 𝓞 E →+* ℂ
  have hcard : Fintype.card Ix = Fintype.card (E →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← RingOfIntegers.rank, Module.finrank_eq_card_chooseBasisIndex]
  let e₁ : Ix ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let e₂ : Ix ≃ T := (e₁.trans (RingHom.equivRatAlgHom (R := E) (S := ℂ)).symm).trans (resEquiv E)
  let N : Matrix Ix Ix ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ (integralBasis E) e₁
  have hN : N.det ≠ 0 := by
    intro h
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (integralBasis E) e₁
    have h2 := Algebra.discr_not_zero_of_basis ℚ (integralBasis E)
    apply h2
    have : algebraMap ℚ ℂ (Algebra.discr ℚ (integralBasis E)) = 0 := by
      rw [h1]; show N.det ^ 2 = 0; rw [h]; simp
    simpa using this
  let A : Matrix T Ix ℂ := Matrix.of fun σ a => σ (b a)
  have hA : A = Nᵀ.submatrix e₂.symm (Equiv.refl Ix) := by
    ext σ a
    obtain ⟨j, rfl⟩ := e₂.surjective σ
    simp only [A, Matrix.of_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.transpose_apply, N,
      Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.reindex_apply, Equiv.refl_apply,
      Equiv.refl_symm, Equiv.symm_symm]
    simp [e₂, resEquiv, b, integralBasis_apply]
    rfl
  have hNu : IsUnit Nᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hN
  let B : Matrix Ix T ℂ := (Nᵀ)⁻¹.submatrix (Equiv.refl Ix) e₂.symm
  have hAB : A * B = 1 := by
    rw [hA, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hNu, Matrix.submatrix_one_equiv]
  have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_equiv e₂.symm).1 hAB
  have hAB' : ∀ σ τ, ∑ a, B a τ * σ (b a) = (1 : Matrix T T ℂ) σ τ := fun σ τ => by
    rw [← hAB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hBA' : ∀ a c, ∑ τ : T, B a τ * τ (b c) = (1 : Matrix Ix Ix ℂ) a c := fun a c => by
    rw [← hBA, Matrix.mul_apply]
    rfl
  have hcc : ∀ τ : T, (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ := fun τ => by
    ext x; simp
  let cj : T ≃ T := ⟨fun τ => (starRingEnd ℂ).comp τ, fun τ => (starRingEnd ℂ).comp τ, hcc, hcc⟩
  let B' : Matrix Ix T ℂ := Matrix.of fun a τ => starRingEnd ℂ (B a (cj τ))
  have hAB2 : A * B' = 1 := by
    ext σ τ
    have h1 := congrArg (starRingEnd ℂ) (hAB' (cj σ) (cj τ))
    have h2 : (1 : Matrix T T ℂ) (cj σ) (cj τ) = (1 : Matrix T T ℂ) σ τ := by
      simp [Matrix.one_apply, cj.injective.eq_iff]
    rw [h2, map_sum] at h1
    rw [Matrix.mul_apply]
    have h3 : starRingEnd ℂ ((1 : Matrix T T ℂ) σ τ) = (1 : Matrix T T ℂ) σ τ := by
      by_cases h : σ = τ <;> simp [Matrix.one_apply, h]
    rw [h3] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [A, B', Matrix.of_apply, map_mul]
    have : starRingEnd ℂ ((cj σ) (b a)) = σ (b a) := by
      show starRingEnd ℂ (starRingEnd ℂ (σ (b a))) = _
      simp
    rw [this, mul_comm]
  have hB' : B' = B := by
    calc B' = (B * A) * B' := by rw [hBA, Matrix.one_mul]
      _ = B * (A * B') := Matrix.mul_assoc _ _ _
      _ = B := by rw [hAB2, Matrix.mul_one]
  refine ⟨Ix, inferInstance, fun a => b a, fun τ a => B a τ, fun a => b.repr 1 a, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    rw [hAB' τ τ]; simp
  · intro σ τ h
    rw [hAB' σ τ]; simp [Matrix.one_apply, h]
  · intro τ a
    have := congrFun (congrFun hB' a) (cj τ)
    simp only [B', Matrix.of_apply] at this
    have h2 : cj (cj τ) = τ := hcc τ
    rw [h2] at this
    exact this
  · exact b.sum_repr 1
  · intro a
    have h1 : ∀ τ : T, (1 : ℂ) = ∑ c, (b.repr 1 c : ℂ) * τ (b c) := fun τ => by
      have := congrArg τ (b.sum_repr 1)
      simpa using this.symm
    calc ∑ τ : T, B a τ = ∑ τ : T, B a τ * ∑ c, (b.repr 1 c : ℂ) * τ (b c) :=
          Finset.sum_congr rfl fun τ _ => by rw [← h1 τ, _root_.mul_one]
      _ = ∑ c, (b.repr 1 c : ℂ) * ∑ τ : T, B a τ * τ (b c) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => by ring
      _ = (b.repr 1 a : ℂ) := by
          simp only [hBA', Matrix.one_apply]
          simp
end GlobalTheory.CompanionTheory.Ar.MetricOrth
