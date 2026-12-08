-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.compensated_primitive_uniform_linear_difference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:53:58.769482+00:00
-- url     : https://prove2.me/submissions/8e6f9dcc-e8de-45bb-a726-5043f81242e1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t)
    (x z b L y c : ℝ) (hxz : x < z) (hzb : z ≤ b) (hy : y ≤ 0)
    (hC : ContinuousOn W (Icc x z)) (hD : DifferentiableOn ℝ W (Ioo x z))
    (hL : 0 ≤ L) (hDW : ∀ t ∈ Ioo x z, |deriv W t| ≤ L)
    (hc : |c| ≤ 1) :
    let I := fun t => ∫ u in (0 : ℝ)..t, W u
    ‖slope (fun t => I (t+y)-I t-c*W t) x z‖ ≤ 2*W b+L := by
  let I := fun t => ∫ u in (0 : ℝ)..t, W u
  have hI (u v : ℝ) (huv : u ≤ v) (hv : v ≤ b) :
      |I v-I u| ≤ W b*(v-u) := by
    have H : I v-I u = ∫ t in u..v,W t := by
      have hh := intervalIntegral.integral_add_adjacent_intervals
        (hM.intervalIntegrable (μ := volume) (a := 0) (b := u)) (hM.intervalIntegrable (μ := volume) (a := u) (b := v))
      change I u + (∫ t in u..v,W t) = I v at hh
      linarith
    have hn : 0 ≤ ∫ t in u..v,W t := intervalIntegral.integral_nonneg_of_forall huv h0
    rw [H,abs_of_nonneg hn]
    have hm := intervalIntegral.integral_mono_on (μ := volume) huv hM.intervalIntegrable
      (intervalIntegrable_const (c := W b)) (fun t ht => hM (ht.2.trans hv))
    simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hm
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope' W hxz hC hD
  have hdz : 0 < z-x := sub_pos.mpr hxz
  have hWW : |W z-W x| ≤ L*(z-x) := by
    have H := hDW t ht
    rw [he,slope_def_field,abs_div,abs_of_pos hdz] at H
    exact (div_le_iff₀ hdz).mp H
  have hA := hI (x+y) (z+y) (by linarith) (by linarith)
  rw [show z+y-(x+y)=z-x by ring] at hA
  have hB := hI x z hxz.le hzb
  have hh : |c*(W z-W x)| ≤ L*(z-x) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by simpa using hWW)
  change ‖slope (fun t => I (t+y)-I t-c*W t) x z‖ ≤ _
  rw [Real.norm_eq_abs,slope_def_field,abs_div,abs_of_pos hdz]
  apply (div_le_iff₀ hdz).2
  have hh' : (I (z+y)-I z-c*W z)-(I (x+y)-I x-c*W x) =
      (I (z+y)-I (x+y))-(I z-I x)-c*(W z-W x) := by ring
  rw [hh']
  have h1 := abs_sub (I (z+y)-I (x+y)) (I z-I x)
  have h2 := abs_sub ((I (z+y)-I (x+y))-(I z-I x)) (c*(W z-W x))
  nlinarith
