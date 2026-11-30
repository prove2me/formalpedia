-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.height_ge_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:34.813138+00:00
-- url     : https://prove2.me/submissions/737d6049-4f15-4b72-8646-3f26afef452d

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_de.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_local_bound
import Theorems.hex_5a.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_support_finite
import Theorems.hex_d9.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_product_formula
import Theorems.hex_1a.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_log_support_finite
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y →
    ∀ (a : K → ℤ) (u : Ω) (q m : ℕ), 0 < q → 0 < m → (m : Ω) * u ^ q ∈ chartLatNm y a q →
    ∀ (φ : ((Σ k, ι k) → ℂ) → ℝ) (L : Type) [Field L] [NumberField L],
    ∀ w ∈ ptsOver L (mCoordIdeal y), ∀ val : L, val ≠ 0 → HasVal y a u w val →
      (Module.finrank ℚ L : ℝ)⁻¹ * (∑ σ : L →+* ℂ, (φ (fun p => σ (w p)) - Real.log ‖σ val‖)) -
        Real.log m / q ≤ ptHt (fun k => (a k : ℝ)) φ L w := by
  intro K _ ι _ Ω _ y d _ _ a u q m hq hm hu φ L _ _ w hw val hval hv
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set F : FinitePlace L → ℝ := fun v => ∑ k, (a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) with hF
  have hFs : (Function.support F).Finite := support_finite w hw.1 _
  have hms := log_support_finite hm0
  have hvs := log_support_finite hval
  classical
  set T : Finset (FinitePlace L) := hFs.toFinset ∪ hms.toFinset ∪ hvs.toFinset with hT
  have eF : ∑ᶠ v, F v = ∑ v ∈ T, F v := finsum_eq_sum_of_support_subset _ (by
    intro v hv'; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hT]
    exact Or.inl (Or.inl (hFs.mem_toFinset.2 hv')))
  have eM : ∑ᶠ v : FinitePlace L, Real.log (v (m : L)) = ∑ v ∈ T, Real.log (v (m : L)) :=
    finsum_eq_sum_of_support_subset _ (by
      intro v hv'; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hT]
      exact Or.inl (Or.inr (hms.mem_toFinset.2 hv')))
  have eV : ∑ᶠ v : FinitePlace L, Real.log (v val) = ∑ v ∈ T, Real.log (v val) :=
    finsum_eq_sum_of_support_subset _ (by
      intro v hv'; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hT]
      exact Or.inr (hvs.mem_toFinset.2 hv'))
  have hsum : ∑ᶠ v : FinitePlace L, Real.log (v (m : L)) + q * ∑ᶠ v : FinitePlace L, Real.log (v val) ≤
      q * ∑ᶠ v, F v := by
    rw [eF, eM, eV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => local_bound v y a u q m hm hu w hw hval hv
  have hn : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast Module.finrank_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : ∑ σ : L →+* ℂ, Real.log ‖σ (m : L)‖ = Module.finrank ℚ L * Real.log m := by
    simp [Finset.card_univ, NumberField.Embeddings.card]
  rw [product_formula _ hm0, product_formula _ hval, hcard] at hsum
  unfold ptHt
  beta_reduce
  rw [Finset.sum_sub_distrib]
  set Φ := ∑ σ : L →+* ℂ, φ fun p => σ (w p)
  set Λ := ∑ σ : L →+* ℂ, Real.log ‖σ val‖
  set n : ℝ := (Module.finrank ℚ L : ℝ)
  have hF' : ∑ᶠ v : FinitePlace L, ∑ k, (a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) = ∑ᶠ v, F v := rfl
  rw [hF']
  set S := ∑ᶠ v, F v
  have h3 : S - (-Λ - n * Real.log m / q) = (q * S - (-(n * Real.log m) + q * -Λ)) / q := by
    field_simp
    ring
  have h3' : 0 ≤ S - (-Λ - n * Real.log m / q) := by
    rw [h3]
    exact div_nonneg (sub_nonneg.2 hsum) hqr.le
  have h4 : n⁻¹ * (S + Φ) - (n⁻¹ * (Φ - Λ) - Real.log m / q) =
      n⁻¹ * (S - (-Λ - n * Real.log m / q)) := by
    field_simp
    ring
  have h5 := mul_nonneg (inv_pos.2 hn).le h3'
  rw [← h4] at h5
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
