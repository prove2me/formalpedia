-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.killingPrimitiveLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:57.595285+00:00
-- url     : https://prove2.me/submissions/20bc6921-49bd-43c8-9a06-c626218702e2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (hg : Continuous g) (M p q : ℝ)
    (hM : 0 ≤ M) (hG : ∀ t, ‖g t‖ ≤ M) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let K (x : ℝ) := q*(∫ u in (0:ℝ)..x,g u)+p*(∫ u in (0:ℝ)..(min x 0),g u)
    LipschitzWith (((p+q)*M).toNNReal) K ∧
      ∀ x ≠ 0, HasDerivAt K ((q+(if x < 0 then p else 0))*g x) x := by
  dsimp only
  let G (x : ℝ) := ∫ u in (0:ℝ)..x,g u
  let K (x : ℝ) := q*G x+p*G (min x 0)
  have hD (x : ℝ) : HasDerivAt G (g x) x :=
    (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hGL (x y : ℝ) : ‖G x-G y‖ ≤ M*‖x-y‖ := by
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hG t)
  have hMin (x y : ℝ) : ‖min x 0-min y 0‖ ≤ ‖x-y‖ := by
    rcases le_total x y with h|h
    · have hM := min_le_min_right 0 h
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hM),
        abs_of_nonpos (sub_nonpos.mpr h)]
      rcases le_total y 0 with hy|hy
      · rw [min_eq_left (h.trans hy),min_eq_left hy]
      · rw [min_eq_right hy]
        rcases le_total x 0 with hx|hx
        · rw [min_eq_left hx]
          linarith
        · rw [min_eq_right hx]
          linarith
    · have hM := min_le_min_right 0 h
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hM),
        abs_of_nonneg (sub_nonneg.mpr h)]
      rcases le_total x 0 with hx|hx
      · rw [min_eq_left hx,min_eq_left (h.trans hx)]
      · rw [min_eq_right hx]
        rcases le_total y 0 with hy|hy
        · rw [min_eq_left hy]
          linarith
        · rw [min_eq_right hy]
          linarith
  refine ⟨?_,?_⟩
  · change LipschitzWith _ K
    rw [lipschitzWith_iff_dist_le_mul,Real.coe_toNNReal _ (mul_nonneg (add_nonneg hp hq) hM)]
    intro x y
    simp only [Real.dist_eq, ← Real.norm_eq_abs]
    change ‖q*G x+p*G (min x 0) - (q*G y+p*G (min y 0))‖ ≤ _
    rw [show q*G x+p*G (min x 0)-(q*G y+p*G (min y 0)) =
      q*(G x-G y)+p*(G (min x 0)-G (min y 0)) by ring]
    calc
      _ ≤ ‖q*(G x-G y)‖+‖p*(G (min x 0)-G (min y 0))‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_mul,Real.norm_eq_abs q,Real.norm_eq_abs p,abs_of_nonneg hq,abs_of_nonneg hp]
        have h₁ := mul_le_mul_of_nonneg_left (hGL x y) hq
        have h₂ := mul_le_mul_of_nonneg_left
          ((hGL (min x 0) (min y 0)).trans (mul_le_mul_of_nonneg_left (hMin x y) hM)) hp
        nlinarith
  · intro x hx
    change HasDerivAt K ((q+(if x < 0 then p else 0))*g x) x
    rcases lt_or_gt_of_ne hx with hx|hx
    · rw [if_pos hx]
      apply ((hD x).const_mul (q+p)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hx] with y hy
      unfold K
      rw [min_eq_left (mem_Iio.mp hy).le]
      ring
    · rw [if_neg hx.not_gt,add_zero]
      have h := ((hD x).const_mul q).add (hasDerivAt_const x (p*G 0))
      rw [add_zero] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold K
      rw [min_eq_right (mem_Ioi.mp hy).le]
      rfl
