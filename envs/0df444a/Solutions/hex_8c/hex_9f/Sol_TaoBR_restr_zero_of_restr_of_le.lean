-- Prove2me | solution 1 for TaoBR.restr_zero_of_restr_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:08:03.16446+00:00
-- url     : https://prove2.me/submissions/c2970701-8868-4cee-b59c-8887db52faf4

import Mathlib
import Definitions.hex_2c.hex_4a.Def_TaoBR
import Theorems.hex_ff.hex_5c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_bochner_riesz
import Theorems.hex_15.hex_b0.Thm_TaoBR_restrictionConjecture_of_bochnerRieszConjecture
import Theorems.hex_7d.hex_b8.Thm_TaoBR_parabolicRestrictionConjecture_of_restrictionConjecture
import Theorems.hex_9a.hex_cd.Thm_TaoBR_parabolicBochnerRieszConjecture_of_parabolicRestrictionConjecture

set_option autoImplicit false
open scoped ENNReal
set_option autoImplicit false

open MeasureTheory
open scoped FourierTransform ENNReal

theorem br_fourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (η : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.angularFourier f ((2 * Real.pi) • η) = 𝓕 f η := by
  rw [Real.fourier_eq']
  unfold OAI.Analysis.Fourier.LocalSmoothing.Comparator.angularFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_smul_right, smul_eq_mul]
  congr 1
  congr 1
  push_cast
  ring

theorem br_symbol {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (η : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.bochnerRieszSymbol δ
      (2 * Real.pi) ((2 * Real.pi) • η) = TaoBR.brSymbol δ η := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.bochnerRieszSymbol
    TaoBR.brSymbol TaoBR.plusPow
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi, mul_div_cancel_left₀ _ hpi.ne']
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), Real.zero_rpow hδ.ne']

theorem br_eq {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.bochnerRiesz δ (2 * Real.pi) f =
      TaoBR.bochnerRiesz δ f := by
  funext x
  unfold OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.bochnerRiesz
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.angularInverse TaoBR.bochnerRiesz
    TaoBR.multiplier
  rw [Real.fourierInv_eq']
  have hpi : 0 < 2 * Real.pi := by positivity
  set H : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.bochnerRieszSymbol δ
        (2 * Real.pi) ξ • OAI.Analysis.Fourier.LocalSmoothing.Comparator.angularFourier f ξ with hH
  have hc := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) H
    (2 * Real.pi)
  rw [finrank_euclideanSpace_fin] at hc
  have hpow : 0 < (2 * Real.pi) ^ n := pow_pos hpi n
  have e : ∫ ξ, H ξ = ((2 * Real.pi) ^ n : ℝ) • ∫ η, H ((2 * Real.pi) • η) := by
    rw [hc, smul_smul, abs_inv, abs_of_pos hpow, mul_inv_cancel₀ hpow.ne', one_smul]
  rw [e, smul_smul, inv_mul_cancel₀ hpow.ne', one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [hH, br_fourier, br_symbol δ hδ, inner_smul_right, Complex.real_smul, smul_eq_mul]
  rw [real_inner_comm]
  congr 1
  congr 1
  push_cast
  ring

theorem br_conj (n : ℕ) (hn : 2 ≤ n) : TaoBR.BochnerRieszConjecture n := by
  intro p hp ε hε
  have hδ : max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0 < TaoBR.critIndex n p + ε := by
    unfold TaoBR.critIndex; linarith
  have hδ0 : 0 < TaoBR.critIndex n p + ε := lt_of_le_of_lt (le_max_right _ _) hδ
  obtain ⟨C, hC, hb⟩ :=
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.bochner_riesz n hn p hp _ hδ
  refine ⟨C.toNNReal, fun f => ?_⟩
  have h := (hb (2 * Real.pi) (by positivity) f).2
  rw [br_eq _ hδ0] at h
  simpa [ENNReal.ofReal] using h

open scoped ENNReal

theorem r5_conj_inv (p : ℝ≥0∞) : (TaoBR.conjExp p)⁻¹ = 1 - p⁻¹ := by
  unfold TaoBR.conjExp; rw [inv_inv]

theorem r5_p (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞)
    (hp : p ≤ ENNReal.ofReal (2 * (n + 1) / (n + 3))) :
    (TaoBR.conjExp p)⁻¹.toReal ≤ ((n : ℝ) - 1) / (2 * (n + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [r5_conj_inv p]
  have hc : 0 < 2 * ((n : ℝ) + 1) / (n + 3) := by positivity
  have h1 : ENNReal.ofReal ((n + 3) / (2 * (n + 1))) ≤ p⁻¹ := by
    rw [← ENNReal.inv_le_inv, inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    exact hp
  have h2 : 1 - p⁻¹ ≤ ENNReal.ofReal (((n : ℝ) - 1) / (2 * (n + 1))) := by
    have e : ((n : ℝ) - 1) / (2 * (n + 1)) = 1 - (n + 3) / (2 * (n + 1)) := by
      field_simp; ring
    rw [e, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left h1 1
  have h3 : (1 - p⁻¹) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  calc (1 - p⁻¹).toReal ≤ (ENNReal.ofReal (((n : ℝ) - 1) / (2 * (n + 1)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    _ = _ := ENNReal.toReal_ofReal (by
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        positivity)

theorem r5_q (q : ℝ≥0∞) (hq' : q ≠ ∞) (h1 : 1 < q.toReal) :
    TaoBR.conjExp q = ENNReal.ofReal (q.toReal / (q.toReal - 1)) := by
  unfold TaoBR.conjExp
  have hr : 0 < q.toReal := by linarith
  have e1 : q⁻¹ = ENNReal.ofReal (q.toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal hq']
  rw [e1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by
      have : (q.toReal)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith)]
  congr 1
  field_simp

theorem r5_main (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞)
    (hp : p ≤ ENNReal.ofReal (2 * (n + 1) / (n + 3))) (α : ℝ) (hα : 0 ≤ α) (q : ℝ≥0∞)
    (hq : 1 ≤ q)
    (hq' : 2 + (ENNReal.ofReal (((n : ℝ) + 1) / 2 * (TaoBR.conjExp p)⁻¹.toReal - α))⁻¹ ≤
      TaoBR.conjExp q) :
    q < ENNReal.ofReal (2 * n / (n + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : (1 : ℝ) < 2 * n / (n + 1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  -- `q = ∞` is impossible: `conjExp ∞ = 1 < 2`
  have hqt : q ≠ ∞ := by
    rintro rfl
    have : TaoBR.conjExp ∞ = 1 := by unfold TaoBR.conjExp; simp
    rw [this] at hq'
    have := le_trans le_self_add hq'
    exact absurd this (by norm_num)
  have hr1 : 1 ≤ q.toReal := by
    have := ENNReal.toReal_mono hqt hq; simpa using this
  rcases hr1.eq_or_lt with h1 | h1
  · have : q = 1 := by
      rw [← ENNReal.ofReal_toReal hqt, ← h1, ENNReal.ofReal_one]
    rw [this, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlt
  · rw [r5_q q hqt h1] at hq'
    set β := ((n : ℝ) + 1) / 2 * (TaoBR.conjExp p)⁻¹.toReal - α with hβ
    have hβle : β ≤ ((n : ℝ) - 1) / 4 := by
      have := r5_p n hn p hp
      have e : ((n : ℝ) + 1) / 2 * (((n : ℝ) - 1) / (2 * (n + 1))) = ((n : ℝ) - 1) / 4 := by
        field_simp; ring
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2)
      linarith
    have hβpos : 0 < β := by
      by_contra hb
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hb), ENNReal.inv_zero, add_top] at hq'
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hq')
    rw [← ENNReal.ofReal_inv_of_pos hβpos, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by
        have : 0 < q.toReal - 1 := by linarith
        positivity)] at hq'
    have hb4 : 4 / ((n : ℝ) - 1) ≤ β⁻¹ := by
      have e4 : 4 / ((n : ℝ) - 1) = (((n : ℝ) - 1) / 4)⁻¹ := by rw [inv_div]
      rw [e4]
      exact inv_anti₀ hβpos hβle
    have key : q.toReal < 2 * n / (n + 1) := by
      by_contra hge'
      have hge := not_lt.1 hge'
      have hr0 : 0 < q.toReal - 1 := by linarith
      have hn1 : (0 : ℝ) < n - 1 := by linarith
      rw [div_le_iff₀ (by positivity)] at hge
      have h5 : q.toReal / (q.toReal - 1) ≤ 2 * n / (n - 1) := by
        rw [div_le_div_iff₀ hr0 hn1]; nlinarith
      have h6 : 2 + 4 / ((n : ℝ) - 1) = (2 * n + 2) / (n - 1) := by field_simp; ring
      have h7 : (2 * (n : ℝ)) / (n - 1) < (2 * n + 2) / (n - 1) :=
        div_lt_div_of_pos_right (by linarith) hn1
      linarith
    rw [← ENNReal.ofReal_toReal hqt]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 key

theorem solution (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞) (_hp1 : 1 ≤ p)
    (hp : p ≤ ENNReal.ofReal (2 * (n + 1) / (n + 3))) (α : ℝ) (hα : 0 ≤ α)
    (_hα' : α ≤ ((n : ℝ) + 1) / 2 * (TaoBR.conjExp p)⁻¹.toReal) (_h : TaoBR.Restr n p α) :
    ∀ q : ℝ≥0∞, 1 ≤ q →
      2 + (ENNReal.ofReal (((n : ℝ) + 1) / 2 * (TaoBR.conjExp p)⁻¹.toReal - α))⁻¹ ≤
        TaoBR.conjExp q →
        TaoBR.Restr n q 0 := by
  intro q hq hq'
  exact TaoBR.restrictionConjecture_of_bochnerRieszConjecture n hn (br_conj n hn) q hq
    (r5_main n hn p hp α hα q hq hq')
