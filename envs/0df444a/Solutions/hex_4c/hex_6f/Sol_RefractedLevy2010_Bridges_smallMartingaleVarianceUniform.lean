-- Prove2me | solution 1 for RefractedLevy2010.Bridges.smallMartingaleVarianceUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:13.886264+00:00
-- url     : https://prove2.me/submissions/55c02eee-6d28-40ec-b29a-cd53dabb1fb8

import Mathlib
import Theorems.hex_1d.hex_f7.Thm_RankBasedSDI_LoadBalancing_doob_maximal_ineq_rc
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : ℕ → Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) (𝓕 n) P)
    (hR : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s => M n s ω) (Ici t) t)
    (hI : ∀ n t, Integrable (fun ω => (M n t ω)^2) P)
    (hVar : ∀ t, Tendsto (fun n => ∫ ω,(M n t ω)^2 ∂P) atTop (𝓝 0)) :
    ∀ K : ℝ≥0, ∀ ε > (0 : ℝ),
      Tendsto (fun n => P {ω | ∃ t ≤ K, ε < |M n t ω|}) atTop (𝓝 0) := by
  intro K ε hε
  have hMean : Tendsto (fun n => ∫ ω,|M n K ω| ∂P) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (integral_nonneg fun _ => abs_nonneg _)),?_⟩
    intro a ha
    have ha₂ : 0 < a/2 := by positivity
    filter_upwards [(tendsto_order.mp (hVar K)).2 (a*a) (mul_pos ha ha)] with n hn
    have hB (ω : Ω) : |M n K ω| ≤ a/2 + (M n K ω)^2/(2*a) := by
      have H := sq_nonneg (|M n K ω|-a)
      rw [show (|M n K ω|-a)^2 = (M n K ω)^2-2*a*|M n K ω|+a^2 by
        rw [← sq_abs (M n K ω)]; ring] at H
      have h2 : 0 < 2*a := by positivity
      have H' : |M n K ω|-a/2 ≤ (M n K ω)^2/(2*a) := by
        apply (le_div_iff₀ h2).mpr
        nlinarith only [H]
      linarith only [H']
    have hI' : Integrable (fun ω => a/2 + (M n K ω)^2/(2*a)) P :=
      (integrable_const _).add ((hI n K).div_const _)
    have hInt := integral_mono ((hM n).integrable K).abs hI' hB
    have he : (∫ ω, a/2+(M n K ω)^2/(2*a) ∂P) = a/2 + (∫ ω,(M n K ω)^2 ∂P)/(2*a) := by
      rw [integral_add (integrable_const _) ((hI n K).div_const _),integral_const,integral_div]
      simp
    rw [he] at hInt
    have H : (∫ ω,(M n K ω)^2 ∂P)/(2*a) < a/2 := by
      apply (div_lt_iff₀ (show 0 < 2*a by positivity)).mpr
      nlinarith only [hn]
    linarith only [hInt,H]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ 
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n =>
      RankBasedSDI.LoadBalancing.doob_maximal_ineq_rc P (𝓕 n) (M n) (hM n) (hR n) K hε)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hMean.div_const ε)
  simpa [Function.comp_def] using h
