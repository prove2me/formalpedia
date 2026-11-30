-- Prove2me | solution 1 for Fraction.lt_frac_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:40.855401+00:00
-- url     : https://prove2.me/submissions/8e118e56-4ad0-40e4-b3bb-cc272decccb0

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n m : ℕ} (hn : m < n) :
    Fraction (lt_of_le_of_lt (Nat.zero_le m) hn) (le_of_lt hn) <
    Fraction (lt_of_le_of_lt (Nat.zero_le m) hn) (Nat.succ_le_of_lt hn) := by
  apply Subtype.coe_lt_coe.mp
  exact div_lt_div_of_pos_right
    (show (m : ℝ) < (Nat.succ m : ℝ) by exact_mod_cast Nat.lt_succ_self m)
    (show (0 : ℝ) < (n : ℝ) by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le m) hn)
end Fraction
