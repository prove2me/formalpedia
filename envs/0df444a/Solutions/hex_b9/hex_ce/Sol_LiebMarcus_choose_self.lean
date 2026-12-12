-- Prove2me | solution 1 for LiebMarcus.choose_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:40:48.14459+00:00
-- url     : https://prove2.me/submissions/f4e2f7b2-3406-47c8-b33d-47bf72ab9451

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_c9.hex_85.Thm_LiebMarcus_choose_eq_zero_of_lt

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution : ∀ m : Nat, choose m m = 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ r ihr =>
    simp only [choose, ihr, choose_eq_zero_of_lt r (r + 1) (Nat.lt_succ_self r)]
