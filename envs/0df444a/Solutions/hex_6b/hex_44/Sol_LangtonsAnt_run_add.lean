-- Prove2me | solution 1 for LangtonsAnt.run_add
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:21.049699+00:00
-- url     : https://prove2.me/submissions/0414f1a7-55df-473e-879f-26412059ca2f

import Definitions.hex_77.hex_a7.Def_LangtonsAnt_Basic

open LangtonsAnt in
theorem solution (m n : Nat) (s : State) : run (m + n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, run_succ, ih, run_succ]
