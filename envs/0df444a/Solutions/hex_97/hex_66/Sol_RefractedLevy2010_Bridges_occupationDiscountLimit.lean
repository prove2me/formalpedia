-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationDiscountLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:10:16.748439+00:00
-- url     : https://prove2.me/submissions/e4a644e1-fd8a-473c-b7fd-98b195c34206

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (B : Set ℝ) (hB : MeasurableSet B) (q : ℝ) (qn : ℕ → ℝ)
    (hq : Antitone qn) (hLim : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => occupation P U (qn n) T B) atTop (𝓝 (occupation P U q T B)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (r : ℝ) (ω : Ω) (t : ℝ) :=
    if U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    then ENNReal.ofReal (Real.exp (-r*t)) else 0
  have hF (r : ℝ) : Measurable (fun z : Ω × ℝ => F r z.1 z.2) := by
    exact (((measurable_const.mul measurable_snd).exp).ennreal_ofReal).ite
      ((hB.preimage (hU.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst)))
      measurable_const
  have hMono (ω : Ω) (t : ℝ) (ht : 0 ≤ t) : Monotone (fun n => F (qn n) ω t) := by
    intro i j hij
    by_cases h : U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    · simp only [F,if_pos h]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hq hij)) ht))
    · simp only [F,if_neg h,le_refl]
  have hBound (r : ℝ) : Measurable (fun ω => ∫⁻ t,F r ω t ∂ν) := (hF r).lintegral_prod_right'
  have hPoint (ω : Ω) (t : ℝ) : Tendsto (fun n => F (qn n) ω t) atTop (𝓝 (F q ω t)) := by
    by_cases hw : U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    · simp only [F,if_pos hw]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hLim.neg.mul_const t).rexp)
    · simp only [F,if_neg hw]
      exact tendsto_const_nhds
  have hInner (ω : Ω) : (⨆ n, ∫⁻ t,F (qn n) ω t ∂ν) = ∫⁻ t,F q ω t ∂ν := by
    let G (n : ℕ) (t : ℝ) := if 0 < t then F (qn n) ω t else 0
    have hG (n : ℕ) : Measurable (G n) :=
      ((hF (qn n)).comp (measurable_const.prodMk measurable_id)).ite measurableSet_Ioi measurable_const
    have hGM : Monotone G := by
      intro i j hij t
      by_cases ht : 0 < t
      · simpa only [G,if_pos ht] using hMono ω t ht.le hij
      · simp only [G,if_neg ht,le_refl]
    have hG' (n : ℕ) : (∫⁻ t,G n t ∂ν) = ∫⁻ t,F (qn n) ω t ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      exact if_pos ht
    simp_rw [← hG']
    rw [← lintegral_iSup hG hGM]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    simp only [G,if_pos (show 0 < t from ht)]
    exact iSup_eq_of_tendsto (hMono ω t ht.le) (hPoint ω t)
  have hM : Monotone (fun n ω => ∫⁻ t,F (qn n) ω t ∂ν) := by
    intro i j hij ω
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    exact hMono ω t ht.le hij
  have hAll : (⨆ n, ∫⁻ ω, (∫⁻ t,F (qn n) ω t ∂ν) ∂P) = ∫⁻ ω, (∫⁻ t,F q ω t ∂ν) ∂P := by
    rw [← lintegral_iSup (fun n => hBound (qn n)) hM]
    exact lintegral_congr hInner
  change Tendsto (fun n => ∫⁻ ω, (∫⁻ t,F (qn n) ω t ∂ν) ∂P) atTop
    (𝓝 (∫⁻ ω, (∫⁻ t,F q ω t ∂ν) ∂P))
  rw [← hAll]
  exact tendsto_atTop_iSup (fun i j hij => lintegral_mono (hM hij))
