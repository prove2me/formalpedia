-- Prove2me | solution 1 for TaoBR.parabolicBochnerRieszConjecture
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:03:15.348396+00:00
-- url     : https://prove2.me/submissions/7c6cc69d-ce63-4451-bae9-0e342903eaa8

import Mathlib
import Definitions.hex_2c.hex_4a.Def_TaoBR
import Theorems.hex_ff.hex_5c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_bochner_riesz
import Theorems.hex_15.hex_b0.Thm_TaoBR_restrictionConjecture_of_bochnerRieszConjecture
import Theorems.hex_7d.hex_b8.Thm_TaoBR_parabolicRestrictionConjecture_of_restrictionConjecture
import Theorems.hex_9a.hex_cd.Thm_TaoBR_parabolicBochnerRieszConjecture_of_parabolicRestrictionConjecture

set_option autoImplicit false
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

theorem solution (m : ℕ) (hm : 1 ≤ m) : TaoBR.ParabolicBochnerRieszConjecture m :=
  TaoBR.parabolicBochnerRieszConjecture_of_parabolicRestrictionConjecture m hm
    (TaoBR.parabolicRestrictionConjecture_of_restrictionConjecture m hm
      (TaoBR.restrictionConjecture_of_bochnerRieszConjecture (m + 1) (by omega)
        (br_conj (m + 1) (by omega))))
