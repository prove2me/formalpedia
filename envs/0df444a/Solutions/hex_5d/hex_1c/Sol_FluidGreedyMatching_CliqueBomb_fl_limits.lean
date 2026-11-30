-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_limits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:53.39735+00:00
-- url     : https://prove2.me/submissions/f47c8176-373d-40f1-a4da-ccccb7e604db

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open FluidGreedyMatching.CliqueBomb

namespace FLHelp_limits

lemma gamma_pos (r : ℝ) (hr : 0 ≤ r) : 0 < gamma r := by
  unfold gamma; positivity

lemma theta_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ theta r := by
  unfold theta
  rw [Real.arctan_nonneg]
  positivity

lemma theta_lt (r : ℝ) : theta r < Real.pi / 2 := Real.arctan_lt_pi_div_two _

lemma exp_le (r : ℝ) (_hr : 0 ≤ r) :
    Real.exp ((theta r - theta 1) / Real.sqrt 3) ≤ Real.exp 2 := by
  apply Real.exp_le_exp.mpr
  have h1 := theta_lt r
  have h2 := theta_nonneg 1 (by norm_num)
  have hs : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpi := Real.pi_lt_four
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma hub_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ hubAsRatio r := by
  unfold hubAsRatio; positivity

lemma hub_le (r : ℝ) (hr : 1 ≤ r) : hubAsRatio r ≤ Real.exp 2 / r := by
  unfold hubAsRatio
  have hr0 : 0 < r := by linarith
  have hs : Real.sqrt (gamma r / 7) ≤ r := by
    rw [Real.sqrt_le_left (by linarith)]
    unfold gamma
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have he := exp_le r hr0.le
  have hsn : 0 ≤ Real.sqrt (gamma r / 7) := Real.sqrt_nonneg _
  have hen : 0 ≤ Real.exp ((theta r - theta 1) / Real.sqrt 3) := (Real.exp_pos _).le
  calc r⁻¹ ^ 2 * Real.sqrt (gamma r / 7) * Real.exp ((theta r - theta 1) / Real.sqrt 3)
      ≤ r⁻¹ ^ 2 * r * Real.exp 2 := by
        apply mul_le_mul _ he hen (by positivity)
        exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = Real.exp 2 / r := by field_simp

lemma frac_le (r : ℝ) (hr : 1 ≤ r) : 2 * (r + 2) ^ 2 / (r * gamma r) ≤ 4 / r := by
  have hr0 : 0 < r := by linarith
  have hg := gamma_pos r hr0.le
  rw [div_le_div_iff₀ (by positivity) hr0]
  unfold gamma
  nlinarith

lemma integrand_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ exactIntegrand r := by
  unfold exactIntegrand
  have := hub_nonneg r hr
  have := gamma_pos r hr.le
  positivity

lemma integrand_le (r : ℝ) (hr : 1 ≤ r) : exactIntegrand r ≤ 4 * Real.exp 2 * r ^ (-2 : ℝ) := by
  unfold exactIntegrand
  have hr0 : 0 < r := by linarith
  have h1 := hub_le r hr
  have h2 := frac_le r hr
  have hn := hub_nonneg r hr0
  have hg := gamma_pos r hr0.le
  have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr0.le]; norm_cast
  rw [hrpow]
  calc hubAsRatio r * (2 * (r + 2) ^ 2 / (r * gamma r)) ≤ (Real.exp 2 / r) * (4 / r) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 * Real.exp 2 * (r ^ 2)⁻¹ := by field_simp

lemma integrand_cont : ContinuousOn exactIntegrand (Set.Ioi 0) := by
  intro r hr
  have hr0 : 0 < r := hr
  apply ContinuousAt.continuousWithinAt
  have hg := gamma_pos r hr0.le
  unfold exactIntegrand hubAsRatio theta gamma
  unfold gamma at hg
  have : r * (r ^ 2 + 3 * r + 3) ≠ 0 := by positivity
  fun_prop (disch := first | assumption | positivity)

lemma integrable : IntegrableOn exactIntegrand (Set.Ioi (1 : ℝ)) volume := by
  have hI : IntegrableOn (fun t : ℝ => 4 * Real.exp 2 * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  refine hI.mono' ?_ ?_
  · exact (integrand_cont.mono (fun x (hx : (1:ℝ) < x) => (show (0:ℝ) < x by
      exact lt_trans one_pos hx))).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg x (by linarith))]
    exact integrand_le x hx1.le

lemma hub_tendsto : Tendsto hubAsRatio atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => Real.exp 2 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr using hub_nonneg r hr
  · filter_upwards [eventually_ge_atTop 1] with r hr using hub_le r hr

lemma q_tendsto : Tendsto (fun R : ℝ => R * hubAsRatio R) atTop (𝓝 terminalSatellite) := by
  have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hA : Tendsto (fun R : ℝ => Real.sqrt ((1 + 3 * R⁻¹ + 3 * R⁻¹ ^ 2) / 7)) atTop
      (𝓝 (Real.sqrt ((1 + 3 * 0 + 3 * 0 ^ 2) / 7))) := by
    apply Tendsto.sqrt
    apply Tendsto.div_const
    exact ((tendsto_const_nhds.add (hinv.const_mul 3)).add ((hinv.pow 2).const_mul 3))
  have harg : Tendsto (fun R : ℝ => (2 * R + 3) / Real.sqrt 3) atTop atTop := by
    apply Tendsto.atTop_div_const (Real.sqrt_pos.mpr (by norm_num))
    apply tendsto_atTop_add_const_right
    exact tendsto_id.const_mul_atTop (by norm_num)
  have hth : Tendsto theta atTop (𝓝 (Real.pi / 2)) := by
    unfold theta
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hB : Tendsto (fun R => Real.exp ((theta R - theta 1) / Real.sqrt 3)) atTop
      (𝓝 (Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3))) := by
    apply Tendsto.rexp
    apply Tendsto.div_const
    exact hth.sub tendsto_const_nhds
  have hlim := hA.mul hB
  have hval : Real.sqrt ((1 + 3 * 0 + 3 * 0 ^ 2) / 7) *
      Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) = terminalSatellite := by
    unfold terminalSatellite
    rw [show ((1:ℝ) + 3 * 0 + 3 * 0 ^ 2) / 7 = (7 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  unfold hubAsRatio
  have hgeq : (1 + 3 * R⁻¹ + 3 * R⁻¹ ^ 2) / 7 = (gamma R / 7) / R ^ 2 := by
    unfold gamma; field_simp
  rw [hgeq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le]
  field_simp

end FLHelp_limits

open FLHelp_limits

theorem solution :
    IntegrableOn exactIntegrand (Set.Ici (1 : ℝ)) volume ∧
    Tendsto hubAsRatio atTop (𝓝 0) ∧
    Tendsto (fun R => trajR R 7 + trajR R 4) atTop (𝓝 (3 * rho)) := by
  refine ⟨?_, hub_tendsto, ?_⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrable
  · have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) 1 integrable
      tendsto_id
    have h2 := (q_tendsto.pow 2)
    have h := h1.add h2
    have hrho : 3 * rho = (∫ x in Set.Ioi (1 : ℝ), exactIntegrand x) + terminalSatellite ^ 2 := by
      unfold rho
      rw [integral_Ici_eq_integral_Ioi]
      ring
    rw [hrho]
    refine h.congr' (Eventually.of_forall fun R => ?_)
    simp [trajR]
