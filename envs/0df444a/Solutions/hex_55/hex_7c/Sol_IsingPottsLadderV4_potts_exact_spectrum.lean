-- Prove2me | solution 1 for IsingPottsLadderV4.potts_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:40:48.189334+00:00
-- url     : https://prove2.me/submissions/b925a7af-cf42-444e-ab54-25eccc265ab6

import Mathlib.Tactic.Ring
import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (q : Nat) (a b : Int) :
    (∀ i, i < q → pottsApply q a b (fun _ => 1) i = a + ((q : Int) - 1) * b) ∧
    (∀ v : Nat → Int, sumFin v q = 0 → ∀ i, i < q → pottsApply q a b v i = (a - b) * v i) := by
  have row (v : Nat → Int) (i n : Nat) :
      pottsApply n a b v i =
        b * sumFin v n + (if i < n then (a - b) * v i else 0) := by
    unfold pottsApply
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      rw [sumFin, ih, sumFin, pottsMat]
      by_cases hi : i < n
      · rw [if_pos hi, if_neg (Nat.ne_of_lt hi), if_pos (Nat.lt_succ_of_lt hi)]
        ring
      · by_cases he : i = n
        · subst i
          rw [if_neg (Nat.lt_irrefl n), if_pos rfl, if_pos (Nat.lt_succ_self n)]
          ring
        · rw [if_neg hi, if_neg he, if_neg (show ¬ i < n + 1 by omega)]
          ring
  have ones : sumFin (fun _ => 1) q = (q : Int) := by
    induction q with
    | zero => rfl
    | succ q ih => simp [sumFin, ih]
  constructor
  · intro i hi
    rw [row, if_pos hi, ones]
    ring
  · intro v hv i hi
    rw [row, if_pos hi, hv, mul_zero, zero_add]
