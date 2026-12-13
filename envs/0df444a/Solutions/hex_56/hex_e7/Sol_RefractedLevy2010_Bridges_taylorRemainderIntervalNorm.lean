-- Prove2me | solution 1 for RefractedLevy2010.Bridges.taylorRemainderIntervalNorm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:37.006467+00:00
-- url     : https://prove2.me/submissions/aca49c16-5cbb-4a11-97f7-9c52743a471a

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    |F a-F b-deriv F b*(a-b)| ≤ (b-a)*(∫ z in a..b,|deriv (deriv F) z|) := by
  have hD1 : ContDiffOn ℝ 1 (deriv F) (Ioi 0) :=
    hF.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hD2 : ContinuousOn (deriv (deriv F)) (Ioi 0) :=
    (hD1.deriv_of_isOpen (m := 0) isOpen_Ioi (by decide)).continuousOn
  have hD (t : ℝ) (ht : 0<t) : HasDerivAt F (deriv F t) t :=
    ((hF.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hDD (t : ℝ) (ht : 0<t) : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
    ((hD1.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hCont (s t : ℝ) (hs : 0<s) (hst : s≤t) :
      IntervalIntegrable (deriv (deriv F)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hD2.mono fun z hz=>hs.trans_le hz.1
  have hLoc (s : ℝ) (hs : s∈Icc a b) :
      |deriv F b-deriv F s| ≤ ∫ z in a..b,|deriv (deriv F) z| := by
    have hFTC : (∫ z in s..b,deriv (deriv F) z)=deriv F b-deriv F s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hDD t ((ha.trans_le hs.1).trans_le (uIcc_of_le hs.2 ▸ ht).1))
        (hCont s b (ha.trans_le hs.1) hs.2)
    rw [← hFTC,← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
    rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set ((hCont a b ha hab).norm.1) (.of_forall fun t => norm_nonneg _)
      (.of_forall (Ioc_subset_Ioc_left hs.1))
  have hDcont : ContinuousOn (fun z=>deriv F b-deriv F z) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.sub (hD1.continuousOn.mono fun z hz => ha.trans_le hz.1)
  have hFtc : (∫ z in a..b,deriv F z)=F b-F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=> hD t (ha.trans_le (uIcc_of_le hab ▸ ht).1))
      ((hD1.continuousOn.mono fun z hz => ha.trans_le (uIcc_of_le hab ▸ hz).1).intervalIntegrable)
  have hR : (∫ z in a..b,deriv F b-deriv F z)=F a-F b-deriv F b*(a-b) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hD1.continuousOn.mono fun z hz => ha.trans_le (uIcc_of_le hab ▸ hz).1).intervalIntegrable),
      intervalIntegral.integral_const,hFtc,smul_eq_mul]
    ring
  rw [← hR,← Real.norm_eq_abs]
  let C := ∫ z in a..b,|deriv (deriv F) z|
  calc
    _ ≤ ∫ z in a..b,C := intervalIntegral.norm_integral_le_of_norm_le hab
      (.of_forall fun z hz => by
        have hh := hLoc z (Ioc_subset_Icc_self hz)
        simpa only [Real.norm_eq_abs,abs_sub_comm (deriv F z) (deriv F b)] using hh)
      intervalIntegrable_const
    _ = _ := by rw [intervalIntegral.integral_const]; rfl
