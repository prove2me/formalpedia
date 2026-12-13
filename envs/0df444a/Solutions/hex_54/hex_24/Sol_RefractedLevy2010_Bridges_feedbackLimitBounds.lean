-- Prove2me | solution 1 for RefractedLevy2010.Bridges.feedbackLimitBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:29:50.119796+00:00
-- url     : https://prove2.me/submissions/657cc591-44f3-4f35-9fc7-b66c467f6682

import Mathlib
import Theorems.hex_9c.hex_ea.Thm_RefractedLevy2010_Bridges_orderedFeedbackComparison

-- The comparison used below is the independently published ordered-feedback inequality.

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F : ℝ → ℝ) (hFm : Measurable F) (δ b : ℝ) (hδ : 0 ≤ δ)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hrn : ∀ z, Monotone (fun n => r n z))
    (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s)) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t))) ∧
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ (F s-U s)-(F t-U t) ∧
        (F s-U s)-(F t-U t) ≤ δ*(s-t)) := by
  classical
  have hI (n : ℕ) (l u : ℝ) : IntervalIntegrable (fun s => r n (V n s)) volume l u :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((hrm n).comp (hVm n)).aestronglyMeasurable (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hR n (V n s)).1,abs_one] using (hR n (V n s)).2)
  have hAnti (t : ℝ) (ht : 0 ≤ t) : Antitone (fun n => V n t) := by
    intro n m hnm
    exact RefractedLevy2010.Bridges.orderedFeedbackComparison
      F (V n) (V m) (r n) (r m) (hrx n) (fun z => hrn z hnm)
      δ t hδ ht (hI n) (hI m) (fun s hs => heq n s hs.1)
      (fun s hs => heq m s hs.1) t ⟨ht,le_rfl⟩
  have hBound (n : ℕ) (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) :
      (F s-V n s)-(F t-V n t) ≤ δ*(s-t) := by
    have hi : (∫ z in t..s, r n (V n z)) ≤ ∫ _z in t..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs (hI n t s) intervalIntegrable_const
        (fun z _ => (hR n (V n z)).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hi
    have hc := intervalIntegral.integral_interval_sub_left (hI n 0 s) (hI n 0 t)
    have hh := mul_le_mul_of_nonneg_left hi hδ
    rw [← hc] at hh
    rw [heq n s (ht.trans hs),heq n t ht]
    linarith
  have hLower (t : ℝ) (ht : 0 ≤ t) : BddBelow (range fun n => V n t) := by
    refine ⟨F t-δ*t,?_⟩
    rintro _ ⟨n,rfl⟩
    have hb := hBound n 0 t le_rfl ht
    have hb0 : F 0-V n 0 = 0 := by simp [heq n 0 le_rfl]
    rw [hb0,sub_zero,sub_zero] at hb
    linarith
  let U : ℝ → ℝ := fun t => if 0 ≤ t then ⨅ n, V n t else 0
  have hU (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => V n t) atTop (𝓝 (U t)) := by
    simpa only [U,if_pos ht] using tendsto_atTop_ciInf (hAnti t ht) (hLower t ht)
  have hUm : Measurable U := by
    let f : ℕ → ℝ → ℝ := fun n t => if 0 ≤ t then V n t else 0
    refine measurable_of_tendsto_metrizable (f := f)
      (fun n => (hVm n).ite measurableSet_Ici measurable_const)
      (tendsto_pi_nhds.mpr fun t => ?_)
    by_cases ht : 0 ≤ t
    · simpa only [f,if_pos ht] using hU t ht
    · simpa [f,U,ht] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let C : ℝ → ℝ := fun t => F t-U t
  have hC (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) : C s-C t ≤ δ*(s-t) :=
    le_of_tendsto (((hU s (ht.trans hs)).const_sub (F s)).sub ((hU t ht).const_sub (F t)))
      (Eventually.of_forall fun n => hBound n t s ht hs)
  have hClo (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) : 0 ≤ C s-C t := by
    apply ge_of_tendsto (((hU s (ht.trans hs)).const_sub (F s)).sub ((hU t ht).const_sub (F t)))
    refine Eventually.of_forall fun n => ?_
    have hInt : 0 ≤ ∫ z in t..s, r n (V n z) :=
      intervalIntegral.integral_nonneg hs (fun z _ => (hR n (V n z)).1)
    have hc := intervalIntegral.integral_interval_sub_left (hI n 0 s) (hI n 0 t)
    have hh := mul_nonneg hδ hInt
    rw [← hc] at hh
    rw [heq n s (ht.trans hs),heq n t ht]
    linarith
  exact ⟨U,hUm,hU,fun t s ht hs => ⟨hClo t s ht hs,hC t s ht hs⟩⟩
