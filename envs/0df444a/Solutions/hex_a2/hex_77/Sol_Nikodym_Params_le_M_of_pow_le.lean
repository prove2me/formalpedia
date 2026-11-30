-- Prove2me | solution 1 for Nikodym.Params.le_M_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:33:54.843053+00:00
-- url     : https://prove2.me/submissions/36f774c5-c2a8-4e52-9a24-5bcb83bc5cab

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
theorem _root_.solution {a : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ q) : a ≤ M n q := by
  refine Nat.le_floor ?_
  have hn0 : n ≠ 0 := ne_zero_of_one_le hn
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (q : ℝ) ^ (1 / (n : ℝ)) := rpow_nonneg (Nat.cast_nonneg _) _
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  rw [← rpow_le_rpow_iff ha hy hnpos, one_div, rpow_inv_rpow (Nat.cast_nonneg q)
    (Nat.cast_ne_zero.2 hn0)]
  exact mod_cast h
end Nikodym.Params
