-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteMeanFromNonnegativeLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:00.015632+00:00
-- url     : https://prove2.me/submissions/91aab968-2640-4769-b493-7564e277f0a2

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hI : ∀ s > (0:ℝ), Integrable (fun ω => Real.exp (s*Y ω)) P)
    (hM : ∀ s > (0:ℝ), 1 ≤ ∫ ω,Real.exp (s*Y ω) ∂P) :
    Integrable Y P := by
  let Z (ω : Ω) := Real.exp (2*Y ω)
  have hZi : Integrable Z P := hI 2 (by norm_num)
  let S (s : ℝ) (ω : Ω) := (Real.exp (s*Y ω)-1)/s
  let A (s : ℝ) (ω : Ω) := max (S s ω) 0
  let B (s : ℝ) (ω : Ω) := max (-(S s ω)) 0
  have hS (s : ℝ) : Measurable (S s) :=
    (((measurable_const.mul hY).exp.sub_const 1).div_const s)
  have hBs (s : ℝ) : Measurable (B s) := (hS s).neg.max measurable_const
  have hA (s : ℝ) (hs : 0 < s) (hs' : s < 1) (ω : Ω) : A s ω ≤ Z ω := by
    let z := Y ω
    change max ((Real.exp (s*z)-1)/s) 0 ≤ Real.exp (2*z)
    by_cases hz : 0 ≤ z
    · let g (t : ℝ) := Real.exp (t*z)
      obtain ⟨c,hc,H⟩ := exists_deriv_eq_slope g hs (by unfold g; fun_prop) (by unfold g; fun_prop)
      have hD : deriv g c = Real.exp (c*z)*z :=
        (((hasDerivAt_id c).mul_const z).exp.deriv).trans (by simp)
      rw [hD] at H
      have He : (Real.exp (s*z)-1)/s = Real.exp (c*z)*z := by
        simpa only [g,zero_mul,Real.exp_zero,sub_zero] using H.symm
      rw [He,max_eq_left (mul_nonneg (Real.exp_pos _).le hz),show 2*z=z+z from by ring,Real.exp_add]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ hz (Real.exp_pos _).le
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc.2.trans hs').le hz
      · linarith [Real.add_one_le_exp z]
    · have H : (Real.exp (s*z)-1)/s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_ge hz)))) hs.le
      exact max_le (H.trans (Real.exp_pos _).le) (Real.exp_pos _).le
  have hInt (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      (∫⁻ ω, ENNReal.ofReal (B s ω) ∂P) ≤ ENNReal.ofReal (∫ ω,Z ω ∂P) := by
    have hSi : Integrable (S s) P := ((hI s hs).sub (integrable_const 1)).div_const s
    have hAi : Integrable (A s) P := by
      apply hSi.abs.mono' ((hS s).max measurable_const).aestronglyMeasurable
      apply Eventually.of_forall
      intro ω
      change ‖max (S s ω) 0‖ ≤ |S s ω|
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hBi : Integrable (B s) P := by
      apply hSi.abs.mono' (hBs s).aestronglyMeasurable
      apply Eventually.of_forall
      intro ω
      change ‖max (-(S s ω)) 0‖ ≤ |S s ω|
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hSplit : (∫ ω,S s ω ∂P) = (∫ ω,A s ω ∂P)-(∫ ω,B s ω ∂P) := by
      rw [← integral_sub hAi hBi]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change S s ω = max (S s ω) 0 - max (-(S s ω)) 0
      by_cases h : 0 ≤ S s ω
      · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      · have h' : S s ω ≤ 0 := le_of_not_ge h
        simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
    have hNonneg : 0 ≤ ∫ ω,S s ω ∂P := by
      simp only [S,integral_div,integral_sub (hI s hs) (integrable_const 1)]
      simpa using div_nonneg (sub_nonneg.mpr (hM s hs)) hs.le
    have hAB : (∫ ω,B s ω ∂P) ≤ ∫ ω,A s ω ∂P := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall fun ω => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hAB.trans (integral_mono hAi hZi (hA s hs hs')))
  have hlim (ω : Ω) : Tendsto (fun s => S s ω) (𝓝[>] 0) (𝓝 (Y ω)) := by
    have hD := ((hasDerivAt_id (0:ℝ)).mul_const (Y ω)).exp
    have hD' : HasDerivWithinAt (fun t => Real.exp (t*Y ω)) (Y ω) (Ioi 0) 0 := by
      simpa only [id_eq,zero_mul,Real.exp_zero,one_mul] using (hD.hasDerivWithinAt (s := Ioi (0:ℝ)))
    have hL := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi (a := (0 : ℝ)))).mp hD'
    refine hL.congr ?_
    intro t
    rw [slope_def_field,zero_mul,Real.exp_zero,sub_zero]
  have hNeg : (∫⁻ ω,ENNReal.ofReal (max (-(Y ω)) 0) ∂P) ≤ ENNReal.ofReal (∫ ω,Z ω ∂P) := by
    calc
      _ = ∫⁻ ω, liminf (fun s => ENNReal.ofReal (B s ω)) (𝓝[>] 0) ∂P := by
        apply lintegral_congr
        intro ω
        have HH : Tendsto (fun s => B s ω) (𝓝[>] 0) (𝓝 (max (-(Y ω)) 0)) :=
          (hlim ω).neg.max tendsto_const_nhds
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp HH).liminf_eq.symm
      _ ≤ liminf (fun s => ∫⁻ ω,ENNReal.ofReal (B s ω) ∂P) (𝓝[>] (0:ℝ)) :=
        lintegral_liminf_le (fun s => (hBs s).ennreal_ofReal)
      _ ≤ _ := by
        have hv : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
        exact liminf_le_of_frequently_le ((hv.mono (fun s hs => hInt s hs.1 hs.2)).frequently)
  have hNI : Integrable (fun ω => max (-(Y ω)) 0) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hY.neg.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun _ => le_max_right _ _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNeg)
  have hPI : Integrable (fun ω => max (Y ω) 0) P := by
    apply hZi.mono' (hY.max measurable_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (Real.exp_pos _).le
    by_cases h : 0 ≤ Y ω
    · change Y ω ≤ Real.exp (2*Y ω)
      linarith [Real.add_one_le_exp (2*Y ω)]
    · exact (le_of_not_ge h).trans (Real.exp_pos _).le
  apply (hPI.sub hNI).congr
  apply Eventually.of_forall
  intro ω
  by_cases h : 0 ≤ Y ω
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have h' : Y ω ≤ 0 := le_of_not_ge h
    simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
