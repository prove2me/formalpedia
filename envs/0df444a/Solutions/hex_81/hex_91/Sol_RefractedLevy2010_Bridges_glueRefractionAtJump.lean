-- Prove2me | solution 1 for RefractedLevy2010.Bridges.glueRefractionAtJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:51:12.154436+00:00
-- url     : https://prove2.me/submissions/db3028a4-5680-44c0-b008-fc69d9fd0e8d

import Mathlib

open MeasureTheory Set

theorem solution (F u v : ℝ → ℝ) (δ a b : ℝ) (ha : 0 ≤ a)
    (hu : Measurable u) (hv : Measurable v)
    (hEarly : ∀ t ∈ Ico (0 : ℝ) a, u t = F t - δ *
      ∫ s in (0 : ℝ)..t, if b < u s then (1 : ℝ) else 0)
    (hLate : ∀ t ≥ a, v t = F t - δ *
      ((∫ s in (0 : ℝ)..a, if b < u s then (1 : ℝ) else 0) +
       ∫ s in a..t, if b < v s then (1 : ℝ) else 0)) :
    let w : ℝ → ℝ := fun t => if t < a then u t else v t
    Measurable w ∧ ∀ t ≥ 0, w t = F t - δ *
      ∫ s in (0 : ℝ)..t, if b < w s then (1 : ℝ) else 0 := by
  let w : ℝ → ℝ := fun t => if t < a then u t else v t
  have hw : Measurable w := hu.ite measurableSet_Iio hv
  let rate (f : ℝ → ℝ) : ℝ → ℝ := fun s => if b < f s then 1 else 0
  have hRi (f : ℝ → ℝ) (hf : Measurable f) (l r : ℝ) : IntervalIntegrable (rate f) volume l r :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (measurable_const.ite (measurableSet_lt measurable_const hf) measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by by_cases hs : b < f s <;> simp [rate,hs])
  refine ⟨hw,fun t ht => ?_⟩
  change w t = F t - δ * ∫ s in (0 : ℝ)..t, rate w s
  by_cases h : t < a
  · have hEq : (∫ s in (0 : ℝ)..t, rate w s) = ∫ s in (0 : ℝ)..t, rate u s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      simp [rate,w,hs.2.trans_lt h]
    rw [hEq]
    simpa only [w,if_pos h,rate] using hEarly t ⟨ht,h⟩
  · have hat : a ≤ t := le_of_not_gt h
    have hEq1 : (∫ s in (0 : ℝ)..a, rate w s) = ∫ s in (0 : ℝ)..a, rate u s := by
      simp only [intervalIntegral.integral_of_le ha]
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set (f := rate u) Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => by simp [rate,w,hs.2])
    have hEq2 : (∫ s in a..t, rate w s) = ∫ s in a..t, rate v s := by
      simp only [intervalIntegral.integral_of_le hat]
      exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => by simp [rate,w,hs.1.not_gt])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hRi w hw 0 a) (hRi w hw a t),hEq1,hEq2]
    simpa only [w,if_neg h,rate] using hLate t hat
