-- Prove2me | solution 1 for Noba2021.Bridges.scaleKernelPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:51:43.429509+00:00
-- url     : https://prove2.me/submissions/e60c4d4a-165b-460a-ba70-57ba22810b7b

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hmon : Monotone W) (hcont : Continuous W)
    (hneg : ∀ t ≤ 0, W t = 0)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t) :
    let f := (Ioc 0 a).indicator (deriv W)
    Measurable f ∧ Integrable f ∧
      ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a,
        W (x-y) = ∫ t in 0..x, f (t-y) := by
  dsimp only
  let f := (Ioc (0:ℝ) a).indicator (deriv W)
  have hi : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
        ((hmon.monotoneOn _).intervalIntegrable_deriv))
  refine ⟨(measurable_deriv W).indicator measurableSet_Ioc,hi,?_⟩
  intro x hx y hy
  rw [intervalIntegral.integral_comp_sub_right f y,zero_sub]
  have hzero (l u : ℝ) (hlu : l ≤ u) (hu : u ≤ 0) : ∫ t in l..u, f t = 0 := by
    have H : (∫ t in l..u, f t) = ∫ t in l..u, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall (fun t ht => ?_)
      rw [uIoc_of_le hlu] at ht
      exact indicator_of_notMem (fun h => h.1.not_ge (ht.2.trans hu)) _
    rw [H,intervalIntegral.integral_zero]
  rcases le_or_gt (x-y) 0 with h|h
  · rw [hneg _ h,hzero _ _ (by linarith [hx.1]) h]
  · have hs : ∫ t in (-y)..0, f t = 0 := hzero _ _ (neg_nonpos.mpr hy.1.le) le_rfl
    have ht : ∫ t in 0..(x-y), f t = W (x-y) := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hcont.continuousOn
        (fun t ht => (hD t ht.1).hasDerivAt) ((hmon.monotoneOn _).intervalIntegrable_deriv)
      rw [hneg 0 le_rfl,sub_zero] at hh
      refine (intervalIntegral.integral_congr_ae ?_).trans hh
      refine Eventually.of_forall (fun t ht => ?_)
      rw [uIoc_of_le h.le] at ht
      have hta : t ∈ Ioc (0:ℝ) a := ⟨ht.1,by linarith [ht.2,hx.2,hy.1]⟩
      exact indicator_of_mem hta _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := -y) (b := 0))
      (hi.intervalIntegrable (a := 0) (b := x-y)),hs,zero_add,ht]
