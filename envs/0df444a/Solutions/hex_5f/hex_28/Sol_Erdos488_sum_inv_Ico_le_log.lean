-- Prove2me | solution 1 for Erdos488.sum_inv_Ico_le_log
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:20.975199+00:00
-- url     : https://prove2.me/submissions/530ff4c4-451a-4f89-91c8-104357e3cd73

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488
theorem solution {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ T ∈ Ico a b, (1 / (T : ℝ)) ≤ log ((b : ℝ) - 1) - log ((a : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    have hstep : 1 / (b : ℝ) ≤ log (b : ℝ) - log ((b : ℝ) - 1) := by
      have hpos : (0 : ℝ) < b / (b - 1) := div_pos (by linarith) (by linarith)
      have := one_sub_inv_le_log_of_pos hpos
      rw [log_div (by linarith) (by linarith), inv_div] at this
      have e : 1 - ((b : ℝ) - 1) / b = 1 / b := by field_simp; ring
      linarith
    push_cast
    simp only [add_sub_cancel_right]
    linarith
