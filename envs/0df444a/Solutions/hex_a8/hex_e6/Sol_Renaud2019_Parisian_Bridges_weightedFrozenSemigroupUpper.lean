-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.weightedFrozenSemigroupUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:12:16.213265+00:00
-- url     : https://prove2.me/submissions/960c93ed-fd4e-4e68-bea8-a20194736466

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_4e.hex_16.Thm_Renaud2019_Parisian_Bridges_weightedFrozenReserveConditionalSet
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s < t)
    (f Γ : ℝ → ℝ) (hf : Measurable f) (hΓ : Measurable Γ)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R)
    (w : Ω → ℝ) (hw : Measurable[𝓕 s] w) (hwb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hstep : ∀ y ∈ Icc (-R) R, |(∫ η, f (y+L.X (t-s) η) ∂P)-f y-((t-s : ℝ≥0):ℝ)*Γ y|
       ≤ ((t-s : ℝ≥0):ℝ)*ε) :
    (∫ ω in S, w ω*(f (U ω+(L.X t ω-L.X s ω))-f (U ω)) ∂P) ≤
      ((t-s : ℝ≥0):ℝ)*((∫ ω in S, w ω*Γ (U ω) ∂P)+ε) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let h := ((t-s : ℝ≥0):ℝ)
  let A (ω : Ω) := ∫ η, f (U ω+L.X (t-s) η) ∂P
  let Z (ω : Ω) := f (U ω+(L.X t ω-L.X s ω))
  have hh : 0 < h := by exact_mod_cast tsub_pos_of_lt hst
  have hmU := hU.mono (𝓕.le s) le_rfl
  have hmw := hw.mono (𝓕.le s) le_rfl
  have hmX (r : ℝ≥0) := (L.adapted r).mono (𝓕.le r) le_rfl
  have hAi : Measurable A := by
    have H : Measurable (Function.uncurry (fun ω η => f (U ω+L.X (t-s) η))) :=
      hf.comp ((hmU.comp measurable_fst).add ((hmX (t-s)).comp measurable_snd))
    exact H.stronglyMeasurable.integral_prod_right.measurable
  have hZm := hf.comp (hmU.add ((hmX t).sub (hmX s)))
  have hb (ω : Ω) : A ω ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun η => (hBound _).1),?_⟩
    exact (integral_mono (Integrable.of_mem_Icc 0 1
      (hf.comp (measurable_const.add (hmX (t-s)))).aemeasurable (ae_of_all _ (fun η => hBound _)))
      (integrable_const (1:ℝ)) (fun η => (hBound _).2)).trans_eq (by simp)
  have hG (ω : Ω) (hω : ω ∈ S) : |Γ (U ω)| ≤ (1+h*ε)/h := by
    have H := hstep _ (hB ω hω)
    change |A ω - f (U ω)-h*Γ (U ω)| ≤ h*ε at H
    rw [abs_le] at H
    rw [abs_le]
    constructor
    · apply (neg_le.2 ((le_div_iff₀ hh).2 ?_))
      linarith [(hb ω).1,(hBound (U ω)).2,H.2]
    · apply (le_div_iff₀ hh).2
      linarith [(hb ω).2,(hBound (U ω)).1,H.1]
  have hG' : IntegrableOn (fun ω => w ω*Γ (U ω)) S P := by
    apply Integrable.of_mem_Icc (-((1+h*ε)/h)) ((1+h*ε)/h)
      (hmw.mul (hΓ.comp hmU)).aemeasurable
    filter_upwards [ae_restrict_mem (μ := P) (𝓕.le s _ hS)] with ω hω
    have H : |w ω*Γ (U ω)| ≤ (1+h*ε)/h := by
      rw [abs_mul,abs_of_nonneg (hwb ω).1]
      exact (mul_le_mul_of_nonneg_right (hwb ω).2 (abs_nonneg _)).trans (by simpa using hG ω hω)
    exact ⟨(abs_le.mp H).1,(abs_le.mp H).2⟩
  have hInt (F : Ω → ℝ) (hF : Measurable F) (hF' : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) :
      Integrable (fun ω => w ω*F ω) P :=
    Integrable.of_mem_Icc 0 1 (hmw.mul hF).aemeasurable (ae_of_all _ (fun ω =>
      ⟨mul_nonneg (hwb ω).1 (hF' ω).1,mul_le_one₀ (hwb ω).2 (hF' ω).1 (hF' ω).2⟩))
  have hZ := hInt Z hZm (fun ω => hBound _)
  have hA := hInt A hAi (fun ω => hb ω)
  have hU₀ := hInt (fun ω => f (U ω)) (hf.comp hmU) (fun ω => hBound _)
  have hWt := Renaud2019.Parisian.Bridges.weightedFrozenReserveConditionalSet
    L s t hst.le f hf K hK hLip hBound U hU S hS R hR hB w hw hwb
  have H : (∫ ω in S, w ω*A ω-w ω*f (U ω) ∂P) ≤
      ∫ ω in S, h*(w ω*Γ (U ω))+h*ε ∂P := by
    apply integral_mono_ae (hA.sub hU₀).integrableOn ((hG'.const_mul h).add (integrable_const _))
    filter_upwards [ae_restrict_mem (μ := P) (𝓕.le s _ hS)] with ω hω
    have S₀ := le_of_abs_le (hstep _ (hB ω hω))
    change A ω - f (U ω) - h*Γ (U ω) ≤ h*ε at S₀
    have h₀ : A ω - f (U ω) ≤ h*Γ (U ω)+h*ε := by linarith
    have h₁ := mul_le_mul_of_nonneg_left h₀ (hwb ω).1
    have h₂ := mul_le_mul_of_nonneg_right (hwb ω).2 (mul_nonneg hh.le hε)
    change w ω*A ω-w ω*f (U ω) ≤ h*(w ω*Γ (U ω))+h*ε
    calc
      _ = w ω*(A ω-f (U ω)) := by ring
      _ ≤ w ω*(h*Γ (U ω)+h*ε) := h₁
      _ = h*(w ω*Γ (U ω))+w ω*(h*ε) := by ring
      _ ≤ _ := by
        change h*(w ω*Γ (U ω))+w ω*(h*ε) ≤ h*(w ω*Γ (U ω))+h*ε
        linarith
  rw [integral_sub hA.integrableOn hU₀.integrableOn,hWt,
    integral_add (hG'.const_mul h) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul,Measure.real_def] at H
  have hprob : (P S).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one,ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.one_ne_top]
    exact prob_le_one
  have H' := mul_le_mul_of_nonneg_right hprob (mul_nonneg hh.le hε)
  change (∫ ω in S, w ω*(Z ω-f (U ω)) ∂P) ≤ _
  simp_rw [mul_sub]
  rw [integral_sub hZ.integrableOn hU₀.integrableOn]
  change _ ≤ h * _
  linarith
