-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_inverse_forces_escape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:49:20.830484+00:00
-- url     : https://prove2.me/submissions/9d9eda13-4ac9-4e5e-86ec-51b7e584b832

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_ab.hex_27.Thm_Kyprianou_Ch10_LampertiRepair_finite_reciprocal_tail_with_laplace_limit_forces_escape
import Theorems.hex_3d.hex_51.Thm_Kyprianou_Ch10_LampertiRepair_bounded_compensator_and_martingale_limit_give_exponential_limit
import Theorems.hex_ed.hex_27.Thm_Kyprianou_Ch10_LampertiRepair_finite_reciprocal_sections_bound_the_total_budget
import Theorems.hex_73.hex_85.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_budget_bounds_killed_compensator
import Theorems.hex_e1.hex_54.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_capped_compensated_bound
import Theorems.hex_15.hex_d5.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_clamped_martingale_converges
import Theorems.hex_18.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_driver_compensated_is_right_continuous
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x u q : Time) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hq : 0 < (q : ℝ)) :
    ∀ᵐ w ∂X.law x, kill w = ⊤ → Clock.inverse (Clock.reciprocal X.path w) (u : Mass) = ⊤ →
      Tendsto (fun s : Time => X.path s w) atTop atTop := by
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  let L (t : Time) (w : Ω) : ℝ :=
    if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let ψ := Mechanism.psi T q
  let C := (q : ℝ)⁻¹*(u : ℝ)
  let M (t : Time) (w : Ω) := L t w - ψ *
    (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)
  let θ (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  obtain ⟨F,_,_,hm,hr,_,_,hstop⟩ := Kyprianou.Ch10.LampertiRepair.actual_forward_driver_compensated_is_right_continuous X hX T kill hM hI hK x hExp q
  have hStart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one ((X.coordinate_measurable 0) (measurableSet_singleton (x : ℝ)))).mpr
      (X.initial x)
  have hj := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w t => hX.1 w t)
  have hme (w : Ω) : Measurable (fun t : Time => X.path t w) :=
    hj.comp (measurable_id.prodMk measurable_const)
  have hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ θ w → ‖M t w‖ ≤ 1 + |ψ| * C := by
    filter_upwards [hStart] with w hw
    intro t ht
    simpa only [Real.norm_eq_abs] using Kyprianou.Ch10.LampertiRepair.actual_forward_capped_compensated_bound X hX w (show 0 ≤ X.path 0 w by rw [hw]; exact x.coe_nonneg)
      (hme w) (kill w) u t q hq ψ ht
  have hC : 0 ≤ 1 + |ψ| * C := by dsimp [C]; positivity
  have hLim := Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_converges P F.rightCont M hm hr θ (hstop u) (1 + |ψ| * C) hC hBound
  filter_upwards [hLim] with w hw hk hθ
  obtain ⟨l,hl⟩ := hw
  change θ w = ⊤ at hθ
  have hMt : Tendsto (fun t : Time => M t w) atTop (𝓝 l) := by
    simpa only [hθ, min_eq_left (le_top : (↑_ : Mass) ≤ ⊤), ENNReal.toNNReal_coe] using hl
  have hB (t : Time) : Clock.reciprocal X.path w t ≤ (u : Mass) :=
    Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse (fun s z => Clock.positiveReciprocal (X.path s z)) w (u : Mass) t
      (show (t : Mass) ≤ θ w by rw [hθ]; exact le_top)
  have hNon (t : Time) : 0 ≤ L t w := by unfold L; split_ifs <;> positivity
  have hExp (k : ℝ) (hk : 0 < k) (x : ℝ) :
      ENNReal.ofReal (Real.exp (-(k*x))) ≤
        ENNReal.ofReal k⁻¹ * Clock.positiveReciprocal x := by
    by_cases hx : 0 < x
    · simp only [Clock.positiveReciprocal, hx, if_pos]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_inv, ← one_div]
      apply (le_div_iff₀ (mul_pos hk hx)).2
      rw [mul_comm]
      exact (Real.mul_exp_neg_le_exp_neg_one (k*x)).trans
        (Real.exp_le_one_iff.mpr (by norm_num))
    · rw [Clock.positiveReciprocal, if_neg hx,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk)).ne']
      exact le_top
  have hP (t : Time) :
      IntegrableOn (fun r : ℝ => L (Real.toNNReal r) w) (Ioc (0 : ℝ) (t : ℝ)) ∧
        (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w) ≤ C := by
    have H := Kyprianou.Ch10.LampertiRepair.reciprocal_budget_bounds_killed_compensator hExp (fun r => X.path r w) (hme w) (q : ℝ) hq (kill w) u t (hB t)
    exact ⟨H.1,H.2.2⟩
  obtain ⟨v,hv⟩ := Kyprianou.Ch10.LampertiRepair.bounded_compensator_and_martingale_limit_give_exponential_limit (fun s : Time => L s w) ψ C l hNon hP hMt
  have hFull := Kyprianou.Ch10.LampertiRepair.finite_reciprocal_sections_bound_the_total_budget (fun s => X.path s w) u hB
  have hReal := Kyprianou.Ch10.LampertiRepair.finite_reciprocal_tail_with_laplace_limit_forces_escape (fun r : ℝ => X.path (Real.toNNReal r) w) (q : ℝ) hq v
    (by simpa only [L,hk,ENNReal.coe_lt_top,if_true,Function.comp_def] using hv.comp tendsto_real_toNNReal_atTop)
    (hFull.trans_lt ENNReal.coe_lt_top)
  simpa only [Function.comp_def, id_eq, Real.toNNReal_coe] using
    hReal.comp (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (id : Time → Time) atTop atTop))
