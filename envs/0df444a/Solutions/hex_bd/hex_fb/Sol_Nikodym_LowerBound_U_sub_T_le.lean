-- Prove2me | solution 1 for Nikodym.LowerBound.U_sub_T_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:08.199966+00:00
-- url     : https://prove2.me/submissions/fe85482e-5444-4469-a554-3ab48e6edaa0

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
import Theorems.hex_0c.hex_cb.Thm_Nikodym_LowerBound_T_le_U
section
namespace Nikodym.LowerBound
open Finset
private theorem one_le_r {d r : ℕ} (hd : 2 ≤ d) (hr : 8 * d ^ 2 ≤ r) : 1 ≤ r := by
  have hdpos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  exact (Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos hdpos))).trans hr
private theorem one_le_q_sub_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ q - 1 :=
  Nat.le_sub_of_add_le (show 1 + 1 ≤ q from hq)
private theorem U_sub_T_eq {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r) :
    q * (r - 1) + d * (q - 1) - (r * (q - 1) - 1) = (d - 1) * (q - 1) + r := by
  have hle := T_le_U hd hq hr
  have hr1 := one_le_r hd hr
  have hq1 : 1 ≤ q := (by decide : 1 ≤ 2).trans hq
  have hd1 : 1 ≤ d := (by decide : 1 ≤ 2).trans hd
  have hT : 1 ≤ r * (q - 1) := Nat.mul_le_mul hr1 (one_le_q_sub_one hq)
  refine Int.natCast_inj.mp ?_
  simp only [Nat.cast_sub hle, Nat.cast_sub hT, Nat.cast_sub hr1, Nat.cast_sub hq1,
    Nat.cast_sub hd1, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
namespace Nikodym.LowerBound
theorem _root_.solution {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    q * (r - 1) + d * (q - 1) - (r * (q - 1) - 1) ≤ d * q := by
  have hd1 : 1 ≤ d := (by decide : 1 ≤ 2).trans hd
  rw [U_sub_T_eq hd hq hr]
  calc
    (d - 1) * (q - 1) + r ≤ (d - 1) * q + r := Nat.add_le_add_right
      (Nat.mul_le_mul_left (d - 1) (Nat.sub_le q 1)) _
    _ ≤ (d - 1) * q + q := Nat.add_le_add_left hrq _
    _ = d * q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd1]
end Nikodym.LowerBound
