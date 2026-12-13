-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rampRecognizesHardSolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.508029+00:00
-- url     : https://prove2.me/submissions/36a7c79f-41b6-4c34-876d-9477a76f0abd

import Mathlib
import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (F U : ℝ → ℝ) (hU : Measurable U)
    (V r : ℕ → ℝ → ℝ) (hV : ∀ n, Measurable (V n))
    (hrm : ∀ n, Measurable (r n)) (hrx : ∀ n, Monotone (r n))
    (hrb : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (he : ∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)
    (hVeq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s))
    (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn V U atTop (Icc 0 T) := by
  let g (s : ℝ) := if b < U s then (1 : ℝ) else 0
  let E (n : ℕ) (s : ℝ) := |g s-r n (U s)|
  let H (n : ℕ) (t : ℝ) := F t-δ*(∫ s in (0 : ℝ)..t,g s-r n (U s))
  have hgm : Measurable g := measurable_const.ite (measurableSet_lt measurable_const hU) measurable_const
  have hgb (s : ℝ) : 0 ≤ g s ∧ g s ≤ 1 := by by_cases h : b < U s <;> simp [g,h]
  have hgi (a c : ℝ) : IntervalIntegrable g volume a c :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hgm.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs,abs_of_nonneg (hgb s).1] using (hgb s).2)
  have hri (n : ℕ) (L : ℝ → ℝ) (hLm : Measurable L) (a c : ℝ) :
      IntervalIntegrable (fun s => r n (L s)) volume a c :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ((hrm n).comp hLm).aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs,abs_of_nonneg (hrb n (L s)).1] using (hrb n (L s)).2)
  have hE (n : ℕ) (s : ℝ) : E n s ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hgb s).1,(hgb s).2,(hrb n (U s)).1,(hrb n (U s)).2]
  have hI (n : ℕ) (a c : ℝ) : IntervalIntegrable (E n) volume a c :=
    ((hgi a c).sub (hri n U hU a c)).abs
  have hTend : Tendsto (fun n => ∫ s in (0 : ℝ)..T,E n s) atTop (𝓝 0) := by
    have HH : Tendsto (fun n => ∫ s in (0 : ℝ)..T,E n s) atTop
        (𝓝 (∫ _s in (0 : ℝ)..T,(0 : ℝ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
      · exact Eventually.of_forall fun n => (hgm.sub ((hrm n).comp hU)).abs.aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
          simpa only [Real.norm_eq_abs,abs_abs,E] using hE n s
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun s _ => ?_
        simpa only [E,g,sub_self,abs_zero] using ((hr (U s)).const_sub (g s)).abs
    simpa only [intervalIntegral.integral_zero] using HH
  have hHE (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      U t = H n t - δ*(∫ s in (0 : ℝ)..t,r n (U s)) := by
    rw [he t ht]
    dsimp only [H]
    change F t-δ*(∫ s in (0 : ℝ)..t,g s) = _
    rw [intervalIntegral.integral_sub (hgi 0 t) (hri n U hU 0 t)]
    ring
  let ε (n : ℕ) := δ*(∫ s in (0 : ℝ)..T,E n s)
  have hε (n : ℕ) : 0 ≤ ε n :=
    mul_nonneg hδ (intervalIntegral.integral_nonneg hT (fun _ _ => abs_nonneg _))
  have hDist (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : |H n t-F t| ≤ ε n := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun s => g s-r n (U s)) ht.1
    have h2 := intervalIntegral.integral_mono_interval
      (μ := volume) (f := E n) le_rfl ht.1 ht.2 (Eventually.of_forall (fun _ => abs_nonneg _)) (hI n 0 T)
    simp only [Real.norm_eq_abs] at h1
    have h3 : |∫ s in (0 : ℝ)..t,g s-r n (U s)| ≤ ∫ s in (0 : ℝ)..T,E n s :=
      h1.trans h2
    simpa only [H,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg hδ,ε] using
      mul_le_mul_of_nonneg_left h3 hδ
  have hMain (n : ℕ) : ∀ t ∈ Icc 0 T, |U t-V n t| ≤ 2*ε n :=
    RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability (H n) F U (V n) (r n)
      (hrx n) δ T (ε n) hδ hT (hε n) (hri n U hU) (hri n (V n) (hV n))
      (fun t ht => hHE n t ht.1) (fun t ht => hVeq n t ht.1) (hDist n)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  have hlim : Tendsto (fun n => 2*ε n) atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using (hTend.const_mul δ).const_mul 2
  filter_upwards [(tendsto_order.mp hlim).2 e he] with n hn t ht
  exact (by simpa only [Real.dist_eq] using hMain n t ht : dist (U t) (V n t) ≤ 2*ε n).trans_lt hn
