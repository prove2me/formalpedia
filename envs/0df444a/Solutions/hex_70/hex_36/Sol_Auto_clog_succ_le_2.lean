-- Prove2me | solution 2 for Auto.clog_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:04:06.04762+00:00
-- url     : https://prove2.me/submissions/8da994cf-b85f-4030-96ed-f1039cd5bbfb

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
namespace Auto
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log N) := by
  have hkpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  have hlt : 2 ^ (Nat.clog 2 N - 1) < N :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hltR : ((2:ℝ)) ^ (Nat.clog 2 N - 1) < (N : ℝ) := by exact_mod_cast hlt
  have hcast : (((Nat.clog 2 N - 1 : ℕ)) : ℝ) = ((Nat.clog 2 N : ℕ) : ℝ) - 1 := by
    have h1 : 1 ≤ Nat.clog 2 N := hkpos
    push_cast [Nat.cast_sub h1]
    ring
  have hlog : (((Nat.clog 2 N : ℕ) : ℝ) - 1) * Real.log 2 < Real.log N := by
    have h := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, hcast] at h
    exact h
  have hlog2 : (1:ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hkR : (1:ℝ) ≤ ((Nat.clog 2 N : ℕ) : ℝ) := by exact_mod_cast hkpos
  nlinarith [hlog, hlog2, hkR]
end Auto
