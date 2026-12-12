-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMon_insertVar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:05:23.21575+00:00
-- url     : https://prove2.me/submissions/e3fcb0c4-805e-45b6-90e1-7742542fad3f

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMon env (insertVar x ys) = env x * evalMon env ys := by
  induction ys with
  | nil => simp [insertVar, evalMon]
  | cons y ys ih =>
    simp only [insertVar]
    split
    · simp [evalMon]
    · simp only [evalMon, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env y) (env x), Int.mul_assoc]
