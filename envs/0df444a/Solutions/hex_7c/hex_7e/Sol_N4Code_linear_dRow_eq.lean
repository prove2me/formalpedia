-- Prove2me | solution 1 for N4Code.linear_dRow_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:52.479744+00:00
-- url     : https://prove2.me/submissions/bc67cec3-170d-4773-93d9-bc04d00789b1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_9d.hex_8c.Thm_N4Code_linear_w_i_eq_zero
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_f2.hex_a8.Thm_N4Code_dRow_eq_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (j : Fin 4) (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) j y =
      (if (3).testBit (3 - j.val) then n3 - w_i (linearCode n3 n5 n6) 3 y
        else w_i (linearCode n3 n5 n6) 3 y) +
      (if (5).testBit (3 - j.val) then n5 - w_i (linearCode n3 n5 n6) 5 y
        else w_i (linearCode n3 n5 n6) 5 y) +
      (if (6).testBit (3 - j.val) then n6 - w_i (linearCode n3 n5 n6) 6 y
        else w_i (linearCode n3 n5 n6) 6 y) := by
  rw [dRow_eq_sum]
  let C := linearCode n3 n5 n6
  let F : ℕ → ℕ := fun i => if i.testBit (3 - j.val) then count C i - w_i C i y
    else w_i C i y
  have hzero : ∀ i ∈ Finset.Icc 0 15, i ≠ 3 → i ≠ 5 → i ≠ 6 → F i = 0 := by
    intro i hi hi3 hi5 hi6
    unfold F
    have hw : w_i C i y = 0 :=
      linear_w_i_eq_zero (n3 := n3) (n5 := n5) (n6 := n6) (y := y) hi3 hi5 hi6
    have hc : count C i = 0 := by
      rw [count_eq_card]
      rw [Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro t _
      rcases linear_col_type (n3 := n3) (n5 := n5) (n6 := n6) t with h3 | h5 | h6
      · intro hc
        exact hi3 (hc.symm.trans h3)
      · intro hc
        exact hi5 (hc.symm.trans h5)
      · intro hc
        exact hi6 (hc.symm.trans h6)
    simp [hw, hc]
  have hmain : (∑ i ∈ Finset.Icc 0 15, F i) = F 3 + (F 5 + F 6) := by
    rw [← Finset.sum_erase_add (s := Finset.Icc 0 15) (a := 3) (f := F) (by simp)]
    rw [← Finset.sum_erase_add (s := (Finset.Icc 0 15).erase 3) (a := 5) (f := F)
      (by simp)]
    rw [← Finset.sum_erase_add (s := ((Finset.Icc 0 15).erase 3).erase 5) (a := 6)
      (f := F) (by simp)]
    have hrest : (∑ i ∈ (((Finset.Icc 0 15).erase 3).erase 5).erase 6, F i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi6' : i ≠ 6 := (Finset.mem_erase.mp hi).1
      have hi5' : i ≠ 5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi3' : i ≠ 3 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      have hiIcc : i ∈ Finset.Icc 0 15 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2
      exact hzero i hiIcc hi3' hi5' hi6'
    rw [hrest]
    simp
    ac_rfl
  change (∑ i ∈ Finset.Icc 0 15, F i) =
      ((if (3).testBit (3 - j.val) then n3 - w_i C 3 y else w_i C 3 y) +
        (if (5).testBit (3 - j.val) then n5 - w_i C 5 y else w_i C 5 y)) +
          (if (6).testBit (3 - j.val) then n6 - w_i C 6 y else w_i C 6 y)
  rw [hmain]
  simp [F, C]
  rw [linear_count_3, linear_count_5, linear_count_6]
  ac_rfl
end N4Code
