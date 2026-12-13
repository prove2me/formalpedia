-- Prove2me | solution 1 for RefractedLevy2010.Bridges.uniformWeightedDerivativeLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:30:23.65432+00:00
-- url     : https://prove2.me/submissions/b55293ff-862e-4864-8889-a1da3660a19c

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000

theorem solution (F G : ℝ → ℝ) (Fn Gn : ℕ → ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hFn : ∀ n, AbsolutelyContinuousOnInterval (Fn n) a b)
    (hGn : ∀ n, ContinuousOn (Gn n) (uIcc a b))
    (hMon : ∀ n, Monotone (Fn n))
    (hFu : TendstoUniformlyOn Fn F atTop (uIcc a b))
    (hGu : TendstoUniformlyOn Gn G atTop (uIcc a b)) :
    Tendsto (fun n => ∫ s in a..b, Gn n s*deriv (Fn n) s) atTop
      (𝓝 (∫ s in a..b, G s*deriv F s)) := by
  have hFpt (s : ℝ) (hs : s ∈ uIcc a b) : Tendsto (fun n => Fn n s) atTop (𝓝 (F s)) :=
    hFu.tendsto_at hs
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  have hM : Tendsto (fun n => Fn n b-Fn n a) atTop (𝓝 (F b-F a)) :=
    (hFpt b hb).sub (hFpt a ha)
  have hT : Tendsto (fun n => ∫ s in a..b, deriv G s*Fn n s) atTop
      (𝓝 (∫ s in a..b, deriv G s*F s)) := by
    let B (s : ℝ) := ‖deriv G s‖*(‖F s‖+1)
    have hBi : IntervalIntegrable B volume a b :=
      hG.intervalIntegrable_deriv.norm.mul_continuousOn (hF.continuousOn.norm.add continuousOn_const)
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun n =>
        ((hG.intervalIntegrable_deriv.mul_continuousOn (hFn n).continuousOn).def').aestronglyMeasurable
    · have hClose := Metric.tendstoUniformlyOn_iff.mp hFu 1 zero_lt_one
      filter_upwards [hClose] with n hn
      refine Eventually.of_forall fun s hs => ?_
      have hfs := hn s (uIoc_subset_uIcc hs)
      have hN : ‖Fn n s‖ ≤ ‖F s‖+1 :=
        (norm_le_norm_sub_add (Fn n s) (F s)).trans (by
          rw [add_comm (‖F s‖)]
          apply add_le_add_left
          simpa only [dist_eq_norm, norm_sub_rev] using hfs.le)
      simpa only [B,norm_mul] using mul_le_mul_of_nonneg_left hN (norm_nonneg (deriv G s))
    · exact hBi
    · exact Eventually.of_forall fun s hs =>
        tendsto_const_nhds.mul (hFpt s (uIoc_subset_uIcc hs))
  have hFixed : Tendsto (fun n => ∫ s in a..b, G s*deriv (Fn n) s) atTop
      (𝓝 (∫ s in a..b, G s*deriv F s)) := by
    have H := (((hFpt b hb).const_mul (G b)).sub ((hFpt a ha).const_mul (G a))).sub hT
    simpa only [← hG.integral_mul_deriv_eq_deriv_mul hF,
      ← (fun n => hG.integral_mul_deriv_eq_deriv_mul (hFn n))] using H
  let C := max 1 (F b-F a+1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hErr : Tendsto (fun n => ∫ s in a..b, (Gn n s-G s)*deriv (Fn n) s) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hQ := Metric.tendstoUniformlyOn_iff.mp hGu (ε/(2*C)) (by positivity)
    have hB : ∀ᶠ n in atTop, Fn n b-Fn n a < C :=
      (tendsto_order.mp hM).2 _ (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    filter_upwards [hQ,hB] with n hun hbn
    rw [dist_zero_right]
    have hBound (s : ℝ) (hs : s ∈ Ioc a b) :
        ‖(Gn n s-G s)*deriv (Fn n) s‖ ≤ (ε/(2*C))*deriv (Fn n) s := by
      have hS : s ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hs
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hMon n).deriv_nonneg]
      apply mul_le_mul_of_nonneg_right _ (hMon n).deriv_nonneg
      simpa only [Real.norm_eq_abs,Real.dist_eq,abs_sub_comm] using (hun s hS).le
    calc
      _ ≤ ∫ s in a..b, (ε/(2*C))*deriv (Fn n) s :=
        intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hBound)
          ((hFn n).intervalIntegrable_deriv.const_mul _)
      _ = (ε/(2*C))*(Fn n b-Fn n a) := by
        rw [intervalIntegral.integral_const_mul,(hFn n).integral_deriv_eq_sub]
      _ < ε := by
        have HH := mul_lt_mul_of_pos_left hbn (div_pos hε (by positivity : 0 < 2*C))
        have HE : ε/(2*C)*C = ε/2 := by field_simp <;> ring
        rw [HE] at HH
        linarith
  have hh := hFixed.add hErr
  rw [add_zero] at hh
  refine hh.congr fun n => ?_
  have hI₁ := (hFn n).intervalIntegrable_deriv.continuousOn_mul hG.continuousOn
  have hI₂ := (hFn n).intervalIntegrable_deriv.continuousOn_mul ((hGn n).sub hG.continuousOn)
  have hI₂' : IntervalIntegrable (fun s => (Gn n s - G s)*deriv (Fn n) s) volume a b := hI₂
  rw [← intervalIntegral.integral_add hI₁ hI₂']
  apply intervalIntegral.integral_congr
  intro s _
  ring
