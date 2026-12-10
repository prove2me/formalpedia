-- Prove2me | solution 1 for ldatum_sub_one_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T00:38:14.702474+00:00
-- url     : https://prove2.me/submissions/7781d8aa-771c-435d-b7e5-afeba2834ab1

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum

open Complex Metric
open scoped Real

theorem logDeriv_sub_one_l (s : ℂ) : logDeriv (fun s : ℂ => s - 1) s = 1 / (s - 1) := by
  rw [logDeriv_apply]
  have : deriv (fun s : ℂ => s - 1) s = 1 := by
    rw [deriv_sub_const, deriv_id'']
  rw [this]

theorem solution : Helfgott.LDatum (fun s : ℂ => s - 1) (fun T : ℝ => |T| + 13) 0 2 where
  diff := differentiable_id.sub_const 1
  center_ge := fun T => by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this; norm_num at this ⊢; linarith
  center_lt := fun T => by
    have : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp; norm_num
    linarith
  bound := fun T w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp; norm_num
    have : ‖w - 1‖ ≤ ‖w - (2 + T * I)‖ + ‖(2 : ℂ) + T * I - 1‖ := by
      calc ‖w - 1‖ = ‖(w - (2 + T * I)) + ((2 : ℂ) + T * I - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  B_ge := fun T => by linarith [abs_nonneg T]
  B_mono := fun T T' h => by linarith
  logB_lin := fun T => by
    have hT0 := abs_nonneg T
    rw [Real.log_div (by positivity) (by norm_num)]
    have h1 : Real.log (|T| + 13) ≤ Real.log 13 + |T| / 13 := by
      have : Real.log (|T| + 13) - Real.log 13 ≤ |T| / 13 := by
        rw [← Real.log_div (by positivity) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (|T| + 13) / 13 by positivity)
        linarith [show (|T| + 13) / 13 - 1 = |T| / 13 by ring]
      linarith
    have h2 : Real.log 13 ≤ 13 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 13 by norm_num); linarith
    have h3 : -Real.log 0.355 ≤ 2 := by
      rw [← Real.log_inv]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.355⁻¹ by norm_num)
      norm_num at this ⊢; linarith
    linarith
  D_nonneg := le_rfl
  nz_strip := fun s h1 h2 => by
    intro h; rw [sub_eq_zero] at h; rw [h] at h2; simp at h2; linarith
  nz_right := fun s h => by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at h; simp at h
  right_bound := fun y => by
    rw [logDeriv_sub_one_l, norm_div, norm_one]
    have hs : ((3 / 2 : ℝ) : ℂ) + y * I - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [div_le_iff₀ (norm_pos_iff.2 hs)]
    have := Complex.abs_re_le_norm (((3 / 2 : ℝ) : ℂ) + y * I - 1)
    simp at this; norm_num at this ⊢; linarith

