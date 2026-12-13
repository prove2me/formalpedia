-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveDriftApproximationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:03.740359+00:00
-- url     : https://prove2.me/submissions/90a85b0c-56fa-46e2-a24a-87a88a2fd584

import Mathlib
import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability
import Theorems.hex_d5.hex_21.Thm_RefractedLevy2010_Bridges_uniformCauchyRealLimit
import Theorems.hex_8c.hex_6a.Thm_RefractedLevy2010_Bridges_thresholdIntegralLimit
import Theorems.hex_50.hex_80.Thm_RefractedLevy2010_Bridges_positiveDriftNoLevelOccupation

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

theorem solution (d δ b : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (F : ℝ → ℝ) (Fn U : ℕ → ℝ → ℝ)
    (hU : ∀ n, Measurable (U n))
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t)
    (hlim : ∀ T ≥ (0 : ℝ), TendstoUniformlyOn Fn F atTop (Icc 0 T))
    (heq : ∀ n t, 0 ≤ t → U n t = Fn n t - δ *
      ∫ s in (0 : ℝ)..t, if b < U n s then (1 : ℝ) else 0) :
    ∃ V : ℝ → ℝ, Measurable V ∧ (∀ t ≥ 0, Tendsto (fun n => U n t) atTop (𝓝 (V t))) ∧
      (∀ t ≥ 0, V t = F t - δ * ∫ s in (0 : ℝ)..t, if b < V s then (1 : ℝ) else 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), V t ≠ b) := by
  classical
  let R : ℝ → ℝ := fun y => if b < y then 1 else 0
  have hRm : Measurable R := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hRmono : Monotone R := by
    intro x y hxy
    by_cases hx : b < x
    · simp [R,hx,hx.trans_le hxy]
    · by_cases hy : b < y <;> simp [R,hx,hy]
  have hRi (f : ℝ → ℝ) (hf : Measurable f) (l r : ℝ) : IntervalIntegrable (fun t => R (f t)) volume l r :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (hRm.comp hf).aestronglyMeasurable (Eventually.of_forall fun t => by
        by_cases h : b < f t <;> simp [R,h])
  have hCauchy (T : ℝ) (hT : 0 ≤ T) :
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ s ∈ Icc 0 T, |U m s-U n s| < ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (hlim T hT)) (ε/8) (by positivity))
    refine ⟨N,fun m hm n hn s hs => ?_⟩
    have hFmn (t : ℝ) (ht : t ∈ Icc 0 T) : |Fn m t-Fn n t| ≤ ε/4 := by
      have hg1 : |Fn m t-F t| < ε/8 := by
        simpa only [Real.dist_eq,abs_sub_comm] using hN m hm t ht
      have hg2 : |Fn n t-F t| < ε/8 := by
        simpa only [Real.dist_eq,abs_sub_comm] using hN n hn t ht
      have hh : |Fn m t-Fn n t| ≤ |Fn m t-F t|+|Fn n t-F t| := by
        rw [abs_sub_comm (Fn n t) (F t)]
        exact abs_sub_le _ _ _
      linarith
    have hh := RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
      (Fn m) (Fn n) (U m) (U n) R hRmono δ T (ε/4) hδ hT (by positivity)
      (hRi _ (hU m)) (hRi _ (hU n))
      (fun t ht => heq m t ht.1) (fun t ht => heq n t ht.1) hFmn s hs
    linarith
  have H (t : ℝ) (ht : 0 ≤ t) : ∃ l : ℝ, Tendsto (fun n => U n t) atTop (𝓝 l) := by
    obtain ⟨V,hV,_⟩ := RefractedLevy2010.Bridges.uniformCauchyRealLimit U (Icc 0 t) (hCauchy t ht)
    exact ⟨V t,hV t ⟨ht,le_rfl⟩⟩
  let V : ℝ → ℝ := fun t => if ht : 0 ≤ t then (H t ht).choose else 0
  have hV (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => U n t) atTop (𝓝 (V t)) := by
    simpa only [V,dif_pos ht] using (H t ht).choose_spec
  have hVM : Measurable V := by
    let A : ℕ → ℝ → ℝ := fun n t => if 0 ≤ t then U n t else 0
    refine measurable_of_tendsto_metrizable (f := A)
      (fun n => (hU n).ite measurableSet_Ici measurable_const) (tendsto_pi_nhds.mpr fun t => ?_)
    by_cases ht : 0 ≤ t
    · simpa only [A,if_pos ht] using hV t ht
    · simpa [A,V,ht] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hFn (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => Fn n t) atTop (𝓝 (F t)) :=
    (hlim t ht).tendsto_at ⟨ht,le_rfl⟩
  let C : ℝ → ℝ := fun s => F s-V s
  have hCb (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) : C s-C t ≤ δ*(s-t) := by
    apply le_of_tendsto (((hFn s (ht.trans hs)).sub (hV s (ht.trans hs))).sub ((hFn t ht).sub (hV t ht)))
    refine Eventually.of_forall fun n => ?_
    have hInt : (∫ z in t..s, R (U n z)) ≤ ∫ _z in t..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs (hRi _ (hU n) t s) intervalIntegrable_const
      (fun z _ => by by_cases h : b < U n z <;> simp [R,h])
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hInt
    have hDiff := intervalIntegral.integral_interval_sub_left (hRi _ (hU n) 0 s) (hRi _ (hU n) 0 t)
    have hD := mul_le_mul_of_nonneg_left hInt hδ
    rw [← hDiff] at hD
    change (Fn n s-U n s)-(Fn n t-U n t) ≤ δ*(s-t)
    rw [heq n s (ht.trans hs), heq n t ht]
    simp only [R] at hD
    linarith
  have hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), V t ≠ b := by
    simpa only [C,sub_sub_cancel] using RefractedLevy2010.Bridges.positiveDriftNoLevelOccupation
      F C d δ b hd hCb hF
  refine ⟨V,hVM,hV,fun t ht => ?_,hn⟩
  have hincl : uIoc (0 : ℝ) t ⊆ Ioi 0 := by
    rw [uIoc_of_le ht]
    exact fun r hr => hr.1
  have hn' := ae_mono (Measure.restrict_mono hincl le_rfl) hn
  have hv' : ∀ᵐ s ∂volume.restrict (uIoc (0 : ℝ) t),
      Tendsto (fun n => U n s) atTop (𝓝 (V s)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc (μ := volume)] with s hs
    exact hV s (hincl hs).le
  have hi := RefractedLevy2010.Bridges.thresholdIntegralLimit U V b t hU hv' hn'
  apply tendsto_nhds_unique (hV t ht)
  exact ((hFn t ht).sub (hi.const_mul δ)).congr (fun n => (heq n t ht).symm)
