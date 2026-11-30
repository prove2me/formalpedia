-- Prove2me | solution 1 for BddSupp.tendsto_logPotReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:58.582975+00:00
-- url     : https://prove2.me/submissions/0dbd2550-3483-4d4c-b8b3-8e619432f440

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_8b.hex_d3.Thm_integrableOn_ball_inv_norm
public import Theorems.hex_eb.hex_95.Thm_integrableOn_ball_log_norm
public import Theorems.hex_e4.hex_f5.Thm_abs_logReg_sub_log_le
public import Theorems.hex_b5.hex_1e.Thm_continuous_logReg
public import Theorems.hex_03.hex_c8.Thm_closedBall_subset_ball_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) (w : ℂ) :
    Tendsto (fun n : ℕ => logPotReg (1 / (n + 1 : ℝ)) f w) atTop (𝓝 (logPot f w)) := by
  set R := ‖w‖ + ρ + 1
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball w R := closedBall_subset_ball_sub le_rfl
  have hg : IntegrableOn (fun η => |Real.log ‖w - η‖| + ‖w - η‖⁻¹) (ball w R) :=
    (integrableOn_ball_sub (integrableOn_ball_log_norm R).abs w).add
      (integrableOn_ball_sub (integrableOn_ball_inv_norm R) w)
  refine tendsto_integral_of_dominated_convergence
    (fun η => (|Real.log ‖w - η‖| + ‖w - η‖⁻¹) * |f η|) (fun n => ?_)
    (hf.abs.integrable_mul measurableSet_ball hg hsub) (fun n => ?_) ?_
  · exact ((continuous_logReg (by positivity)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.meas
  · filter_upwards [ae_ne_point w] with η hη
    have hy : w - η ≠ 0 := sub_ne_zero.2 hη.symm
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hε1 : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h1 := abs_logReg_sub_log_le hε hy
    have hn : 0 < ‖w - η‖ := norm_pos_iff.2 hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h2 : 1 / (n + 1 : ℝ) / ‖w - η‖ ≤ ‖w - η‖⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hε1
    calc |logReg (1 / (n + 1 : ℝ)) (w - η)|
        ≤ |Real.log ‖w - η‖| + |logReg (1 / (n + 1 : ℝ)) (w - η) - Real.log ‖w - η‖| := by
          have := abs_add_le (Real.log ‖w - η‖) (logReg (1 / (n + 1 : ℝ)) (w - η) -
            Real.log ‖w - η‖)
          simpa using this
      _ ≤ _ := by linarith
  · filter_upwards [ae_ne_point w] with η hη
    have hy : w - η ≠ 0 := sub_ne_zero.2 hη.symm
    refine Tendsto.mul_const _ ?_
    have hpos : 0 < ‖w - η‖ ^ 2 := by positivity
    have h0 : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => ‖w - η‖ ^ 2 + (1 / (n + 1 : ℝ)) ^ 2) atTop
        (𝓝 (‖w - η‖ ^ 2)) := by simpa using (h0.pow 2).const_add (‖w - η‖ ^ 2)
    have h2 := ((Real.continuousAt_log hpos.ne').tendsto.comp h1).div_const 2
    have hlog : Real.log ‖w - η‖ = Real.log (‖w - η‖ ^ 2) / 2 := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlog]
    exact h2
end BddSupp
