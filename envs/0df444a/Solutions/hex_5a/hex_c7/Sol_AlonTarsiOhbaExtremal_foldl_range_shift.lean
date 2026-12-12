-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.foldl_range_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:51:08.410353+00:00
-- url     : https://prove2.me/submissions/6cd69840-460d-4653-90ae-78b2fd2744a6

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_1c.hex_48.Thm_AlonTarsiOhbaExtremal_range_succ_foldl

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc x => acc + f x) 0
      = f 0 + (List.range n).foldl (fun acc x => acc + f (x + 1)) 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [range_succ_foldl, ih, range_succ_foldl]
    omega
