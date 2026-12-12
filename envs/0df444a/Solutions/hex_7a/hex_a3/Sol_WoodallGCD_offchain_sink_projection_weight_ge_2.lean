-- Prove2me | solution 2 for WoodallGCD.offchain_sink_projection_weight_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:56:02.99912+00:00
-- url     : https://prove2.me/submissions/000de553-9dde-4708-b0bb-a9ebde9b6279

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec

open WoodallGCD

theorem solution (n : Nat) (y : Nat → Nat) :
    sumFin n (fun c => (y c : Int)) ≥ (leadOnes n y : Int) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change (leadOnes (k + 1) y : Int) ≤ sumFin k (fun c => (y c : Int)) + (y k : Int)
    unfold leadOnes
    cases (inferInstance : Decidable (leadOnes k y = k ∧ y k = 1)) with
    | isTrue h =>
      rw [ite_eq_left_dec h, h.2]
      have h1 : ((k + 1 : Nat) : Int) = (leadOnes k y : Int) + (1 : Int) := by
        rw [Int.natCast_add, h.1]; rfl
      rw [h1]
      exact Int.add_le_add_right ih 1
    | isFalse h =>
      rw [ite_eq_right_dec h]
      exact Int.le_trans ih (Int.le_add_of_nonneg_right (Int.natCast_nonneg (y k)))
