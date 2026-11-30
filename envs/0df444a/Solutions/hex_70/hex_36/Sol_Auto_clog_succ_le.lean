-- Prove2me | solution 1 for Auto.clog_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:17:50.888553+00:00
-- url     : https://prove2.me/submissions/cf43c920-b91c-40e7-9362-e69cd4e5c463

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem solution {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log N) := by
  set c := Nat.clog 2 N with hc
  have hc1 : 1 ≤ c := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < N)
  have hR : ((2:ℝ)) ^ (c - 1) < (N : ℝ) := by
    rw [← hc, Nat.pred_eq_sub_one] at h; exact_mod_cast h
  have hlog : ((c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log N := by
    have := Real.log_lt_log (by positivity) hR
    rwa [Real.log_pow] at this
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h0 : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by positivity
  have hcast : ((c : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hc1]; ring
  rw [hcast]
  nlinarith
