-- Prove2me | solution 1 for Lean4LPD.cZero_le_two_without_m_le_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:11:09.229474+00:00
-- url     : https://prove2.me/submissions/b637ab15-5b67-4451-a189-c7079c154c90

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Definitions.hex_c9.hex_b3.Def_LeanPool_LowWeightPauliDynamics_Constants_C0
public import Theorems.hex_74.hex_28.Thm_Lean4LPD_exp_le_one_div_one_sub
public import Theorems.hex_3a.hex_d3.Thm_Lean4LPD_root_factor_le

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Real
namespace Lean4LPD
theorem _root_.solution {r m G B : ℝ}
    (hrG : 8 * (m + 1) ^ 2 ≤ r * G) (hm1 : 1 ≤ m) (hr5 : 5 ≤ r) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    cZero r m G B ≤ 2 := by
  -- `exp_factor_le` cannot be reused: it takes `Admissible`, and `m ≤ r` is not derivable
  -- here — `(5, 100, 20000)` satisfies everything else and violates it. Argument inlined.
  have hrpos : (0 : ℝ) < r := by linarith
  have hm2 : (2 : ℝ) ≤ m + 1 := by linarith
  have hrGpos : 0 < r * G := lt_of_lt_of_le (by nlinarith) hrG
  have hfrac : (r + 1) / r ≤ 6 / 5 := by
    rw [div_le_div_iff₀ hrpos (by norm_num)]; linarith
  have hexp : exp (9 / 4 * (m + 1) / (r * G)) ≤ 64 / 55 := by
    have hkey : 9 / 4 * (m + 1) / (r * G) ≤ 9 / 64 := by
      rw [div_le_iff₀ hrGpos]; nlinarith only [hrG, hm2]
    calc exp (9 / 4 * (m + 1) / (r * G))
        ≤ exp (9 / 64) := Real.exp_le_exp.mpr hkey
      _ ≤ 1 / (1 - 9 / 64) := exp_le_one_div_one_sub (by norm_num)
      _ = 64 / 55 := by norm_num
  have hroot := root_factor_le hm1 hB0 hB1
  have hexppos : (0 : ℝ) < exp (9 / 4 * (m + 1) / (r * G)) := Real.exp_pos _
  have hrootpos : (0 : ℝ) ≤ (1 + B) ^ ((1 : ℝ) / (m + 1)) := Real.rpow_nonneg (by linarith) _
  have hs : Real.sqrt 2 ≤ 1.4143 := by
    have h2 : Real.sqrt 2 ≤ Real.sqrt (1.4143 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hchain : cZero r m G B ≤ 6 / 5 * (64 / 55) * Real.sqrt 2 := by
    unfold cZero
    exact mul_le_mul (mul_le_mul hfrac hexp hexppos.le (by norm_num)) hroot hrootpos
      (by norm_num)
  nlinarith only [hchain, hs, Real.sqrt_nonneg 2]
end Lean4LPD
