-- Prove2me | solution 1 for Nikodym.Params.D_sq_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:59:05.888951+00:00
-- url     : https://prove2.me/submissions/6d2e876b-5666-4ae7-ae6e-16cf6a121038

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {i : ℕ} (hn : 1 ≤ n) :
    ((2 ^ i - 1 : ℕ) : ℝ) * 2 / ((n : ℝ) * 2 ^ i) =
      2 * (1 - (2 : ℝ)⁻¹ ^ i) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have h2 : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsub : ((2 ^ i - 1 : ℕ) : ℝ) = (2 : ℝ) ^ i - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one]
    norm_cast
  rw [hsub]
  have hcast : ((n : ℝ) * 2 ^ i) = (n : ℝ) * (2 : ℝ) ^ i := by norm_cast
  rw [hcast]
  calc
    ((2 : ℝ) ^ i - 1) * 2 / ((n : ℝ) * (2 : ℝ) ^ i)
      = 2 * ((2 : ℝ) ^ i - 1) / ((n : ℝ) * (2 : ℝ) ^ i) := by ring
    _ = 2 * (1 - ((2 : ℝ) ^ i)⁻¹) / n := by
        field [hn0, h2]
    _ = 2 * (1 - (2 : ℝ)⁻¹ ^ i) / n := by rw [inv_pow]
end Nikodym.Params
