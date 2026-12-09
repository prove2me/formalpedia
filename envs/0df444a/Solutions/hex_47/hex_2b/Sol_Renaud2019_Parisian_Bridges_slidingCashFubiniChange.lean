-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingCashFubiniChange
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:00:02.364182+00:00
-- url     : https://prove2.me/submissions/0048a1b7-9c05-4d4c-8095-66a35c5dfd32

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal
set_option autoImplicit false
noncomputable section

open scoped Classical in
theorem solution (μ : Measure ℝ) [SFinite μ] (A : ℝ × ℝ → ℝ)
    (T h : ℝ) (hh : 0 < h)
    (hI : Integrable (fun z : ℝ × ℝ =>
      if z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h) then A z else 0)
      ((volume : Measure ℝ).prod μ)) :
    (∫ s in Ioo (0:ℝ) T, ∫ t in Ico s (s+h), A (s,t) ∂μ) =
      h * (∫ t, (∫ v in Ioo (0:ℝ) 1,
        if t-v*h ∈ Ioo (0:ℝ) T then A (t-v*h,t) else 0) ∂μ) := by
  let G (z : ℝ × ℝ) :=
    if z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h) then A z else 0
  have h₁ (s : ℝ) :
      (∫ t, G (s,t) ∂μ) =
        (Ioo (0:ℝ) T).indicator (fun s => ∫ t in Ico s (s+h), A (s,t) ∂μ) s := by
    by_cases hs : s ∈ Ioo (0:ℝ) T
    · rw [indicator_of_mem hs, ← MeasureTheory.integral_indicator measurableSet_Ico]
      apply MeasureTheory.integral_congr_ae
      apply Eventually.of_forall
      intro t
      change (if s ∈ Ioo (0:ℝ) T ∧ t ∈ Ico s (s+h) then A (s,t) else 0) =
        (Ico s (s+h)).indicator (fun t => A (s,t)) t
      by_cases ht : t ∈ Ico s (s+h)
      · rw [if_pos ⟨hs,ht⟩, indicator_of_mem ht]
      · rw [if_neg (fun H => ht H.2), indicator_of_notMem ht]
    · rw [indicator_of_notMem hs]
      have he : (fun t => G (s,t)) = 0 := by
        funext t
        change (if s ∈ Ioo (0:ℝ) T ∧ t ∈ Ico s (s+h) then A (s,t) else 0) = 0
        rw [if_neg (fun H => hs H.1)]
      rw [he]
      simp
  have h₂ (t : ℝ) :
      (∫ s, G (s,t)) = h*(∫ v in Ioo (0:ℝ) 1,
        if t-v*h ∈ Ioo (0:ℝ) T then A (t-v*h,t) else 0) := by
    let B (s : ℝ) := if s ∈ Ioo (0:ℝ) T then A (s,t) else 0
    have H : (∫ s, G (s,t)) = ∫ s in Ioc (t-h) t, B s := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply MeasureTheory.integral_congr_ae
      apply Eventually.of_forall
      intro s
      have hiff : t ∈ Ico s (s+h) ↔ s ∈ Ioc (t-h) t := by
        simp only [mem_Ico,mem_Ioc]
        constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
      change (if s ∈ Ioo (0:ℝ) T ∧ t ∈ Ico s (s+h) then A (s,t) else 0) =
        (Ioc (t-h) t).indicator B s
      by_cases ht : s ∈ Ioc (t-h) t
      · rw [indicator_of_mem ht]
        simp only [hiff.mpr ht,and_true,B]
      · rw [indicator_of_notMem ht,if_neg (fun H => ht (hiff.mp H.2))]
    rw [H,← integral_of_le (sub_le_self t hh.le)]
    have H' := smul_integral_comp_add_mul (f := B) (a := (0:ℝ)) (b := 1) (-h) t
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one,← sub_eq_add_neg] at H'
    rw [integral_symm (t-h) t] at H'
    have hJ : (∫ v in (0:ℝ)..1, B (t+ -h*v)) =
        ∫ v in Ioo (0:ℝ) 1, (if t-v*h ∈ Ioo (0:ℝ) T then A (t-v*h,t) else 0) := by
      rw [integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
      apply MeasureTheory.integral_congr_ae
      refine Eventually.of_forall (fun v => ?_)
      have hv : t+ -h*v = t-v*h := by ring
      change B (t+ -h*v) = _
      rw [hv]
    linarith only [H',congrArg (fun y => -h*y) hJ]
  have H := (integral_prod G hI).symm.trans (integral_prod_symm G hI)
  simp_rw [h₁,h₂] at H
  rwa [MeasureTheory.integral_indicator measurableSet_Ioo,MeasureTheory.integral_const_mul] at H
