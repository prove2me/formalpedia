-- Prove2me | solution 1 for Nikodym.Params.D_sq_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:08:57.655843+00:00
-- url     : https://prove2.me/submissions/b015a130-1a12-4f98-bcbb-b110393b3d9d

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_fb.hex_5c.Thm_Nikodym_Params_D_pow_le
import Theorems.hex_61.hex_cc.Thm_Nikodym_Params_D_sq_exp
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Params.D_one

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (1 - (2 : ℝ)⁻¹ ^ i) / n) := by
  have hi1 : 1 ≤ i + 1 := hi.trans (Nat.le_succ i)
  have hnat : D n q (i + 1) ^ (n * 2 ^ i) ≤ q ^ (2 ^ i - 1) := by
    simpa [Nat.add_sub_cancel] using D_pow_le hn hq hi1
  have hx : 0 ≤ (D n q (i + 1) : ℝ) := Nat.cast_nonneg _
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hexp : 0 ≤ (2 : ℝ) / ((n : ℝ) * 2 ^ i) := by positivity
  have hL :
      ((D n q (i + 1) : ℝ) ^ (n * 2 ^ i)) ^ ((2 : ℝ) / ((n : ℝ) * 2 ^ i)) =
        (D n q (i + 1) : ℝ) ^ (2 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hx]
    congr 1
    rw [Nat.cast_mul, Nat.cast_pow]
    field [hn0]
  have hR :
      ((q : ℝ) ^ (2 ^ i - 1 : ℕ)) ^ ((2 : ℝ) / ((n : ℝ) * 2 ^ i)) =
        (q : ℝ) ^ (2 * (1 - (2 : ℝ)⁻¹ ^ i) / n) := by
    rw [← rpow_natCast, ← rpow_mul hq0, ← mul_div_assoc, D_sq_exp hn]
  have hpow : 0 ≤ (D n q (i + 1) : ℝ) ^ (n * 2 ^ i) := pow_nonneg hx _
  have hcast : (D n q (i + 1) : ℝ) ^ (n * 2 ^ i) ≤ (q : ℝ) ^ (2 ^ i - 1) := by
    simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hnat
  have hineq := rpow_le_rpow hpow hcast hexp
  rw [hL, hR, rpow_two] at hineq
  exact hineq
end Nikodym.Params
