-- Prove2me | solution 1 for SimpleMenus.prop_1_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:21:16.10053+00:00
-- url     : https://prove2.me/submissions/df11b17d-0fca-412e-90e2-7f7b8159ff61

import Mathlib
import Definitions.hex_f2.hex_2b.Def_SimpleMenus_pay
import Definitions.hex_b7.hex_95.Def_SimpleMenus_rev
import Definitions.hex_8e.hex_e6.Def_SimpleMenus_ambiguitySet
import Definitions.hex_cc.hex_16.Def_SimpleMenus_natureValue
import Definitions.hex_74.hex_fb.Def_SimpleMenus_homogenizedValue

open MeasureTheory Set SimpleMenus

private lemma measure_Ici_eq_Icc {vbar p : ℝ} (hp : p ∈ Icc 0 vbar) {μ : Measure ℝ}
    (hμ : μ (Icc 0 vbar)ᶜ = 0) : μ (Ici p) = μ (Icc p vbar) := by
  have hsub : Icc p vbar ⊆ Ici p := fun x hx => hx.1
  have hdiff : Ici p \ Icc p vbar ⊆ (Icc 0 vbar)ᶜ := by
    intro x hx
    simp only [mem_sdiff, mem_Ici, mem_Icc, not_and, not_le] at hx
    simp only [mem_compl_iff, mem_Icc, not_and, not_le]
    intro _
    exact hx.2 hx.1
  have hzero : μ (Ici p \ Icc p vbar) = 0 := measure_mono_null hdiff hμ
  have hEq : μ (Ici p) = μ (Icc p vbar) + μ (Ici p \ Icc p vbar) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_Ici.diff measurableSet_Icc)]
    congr 1
    exact (union_diff_cancel hsub).symm
  rw [hEq, hzero, add_zero]

theorem solution (vbar : ℝ) {K n : ℕ} (phi : Fin K → ℝ → ℝ) (v x : Fin n → ℝ)
    (hv_mono : Monotone v) (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (p : ℝ) (hp : p ∈ Icc 0 vbar) :
    natureValue vbar phi v x p = homogenizedValue vbar phi v x p := by
  apply le_antisymm
  · -- natureValue ≤ homogenizedValue
    unfold homogenizedValue
    refine le_iInf₂ fun H hH => ?_
    rcases hH with ⟨hfin, hsupp, hmass, hphi⟩
    set M : ENNReal := H univ with hM_def
    have hM_ge : 1 ≤ M := by
      rw [← hmass]
      exact measure_mono (subset_univ _)
    have hM_ne_zero : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM_ge)
    have hM_ne_top : M ≠ ⊤ := measure_ne_top H univ
    have hMinv_ne_top : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hM_ne_zero
    have hMinv_pos : 0 < M⁻¹ := ENNReal.inv_pos.mpr hM_ne_top
    let F : Measure ℝ := M⁻¹ • H
    have hF_prob : IsProbabilityMeasure F := by
      constructor
      simp only [F, Measure.smul_apply, smul_eq_mul, ← hM_def]
      exact ENNReal.inv_mul_cancel hM_ne_zero hM_ne_top
    have hF_supp : F (Icc 0 vbar)ᶜ = 0 := by
      simp only [F, Measure.smul_apply, smul_eq_mul, hsupp, mul_zero]
    have hF_phi : ∀ k, Integrable (phi k) F ∧ 0 ≤ ∫ w, phi k w ∂F := by
      intro k
      rcases hphi k with ⟨hint, hnonneg⟩
      refine ⟨hint.smul_measure hMinv_ne_top, ?_⟩
      rw [integral_smul_measure]
      exact mul_nonneg ENNReal.toReal_nonneg hnonneg
    have hF_mem : F ∈ ambiguitySet vbar phi := ⟨hF_prob, hF_supp, hF_phi⟩
    have hF_Ici : F (Ici p) = M⁻¹ := by
      rw [measure_Ici_eq_Icc hp hF_supp]
      simp only [F, Measure.smul_apply, smul_eq_mul, hmass, mul_one]
    have hF_Ici_pos : 0 < F (Ici p) := by
      rw [hF_Ici]
      exact hMinv_pos
    have hMinv_toReal_pos : 0 < M⁻¹.toReal :=
      ENNReal.toReal_pos (ne_of_gt hMinv_pos) hMinv_ne_top
    unfold natureValue
    refine (iInf₂_le F hF_mem).trans ((iInf_le _ hF_Ici_pos).trans ?_)
    have hrev : rev v x F = M⁻¹.toReal * ∫ w, pay v x w ∂H := by
      unfold rev
      rw [integral_smul_measure]
      rfl
    rw [hrev, hF_Ici, ← EReal.coe_div, mul_div_cancel_left₀ _ (ne_of_gt hMinv_toReal_pos)]
  · -- homogenizedValue ≤ natureValue
    unfold natureValue
    refine le_iInf₂ fun F hF => le_iInf fun hpos => ?_
    rcases hF with ⟨hprob, hsupp, hphi⟩
    set c : ENNReal := F (Ici p) with hc_def
    have hc_eq : c = F (Icc p vbar) := measure_Ici_eq_Icc hp hsupp
    have hc_ne_zero : c ≠ 0 := ne_of_gt hpos
    have hc_ne_top : c ≠ ⊤ := measure_ne_top F (Ici p)
    have hcinv_ne_top : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc_ne_zero
    let H : Measure ℝ := c⁻¹ • F
    have hH_fin : IsFiniteMeasure H := by
      constructor
      simp only [H, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact lt_top_iff_ne_top.mpr hcinv_ne_top
    have hH_supp : H (Icc 0 vbar)ᶜ = 0 := by
      simp only [H, Measure.smul_apply, smul_eq_mul, hsupp, mul_zero]
    have hH_mass : H (Icc p vbar) = 1 := by
      simp only [H, Measure.smul_apply, smul_eq_mul, ← hc_eq]
      exact ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top
    have hH_phi : ∀ k, Integrable (phi k) H ∧ 0 ≤ ∫ w, phi k w ∂H := by
      intro k
      rcases hphi k with ⟨hint, hnonneg⟩
      refine ⟨hint.smul_measure hcinv_ne_top, ?_⟩
      rw [integral_smul_measure]
      exact mul_nonneg ENNReal.toReal_nonneg hnonneg
    have hH_mem : H ∈ Hset vbar phi p := ⟨hH_fin, hH_supp, hH_mass, hH_phi⟩
    unfold homogenizedValue
    refine (iInf₂_le H hH_mem).trans ?_
    have hint_eq : ∫ w, pay v x w ∂H = rev v x F / c.toReal := by
      unfold rev
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
    rw [hint_eq, ← EReal.coe_div]
