-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.foldl_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:50:51.661131+00:00
-- url     : https://prove2.me/submissions/8056471a-c815-47a2-bdf3-e996cbe1ebc6

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_1c.hex_48.Thm_AlonTarsiOhbaExtremal_range_succ_foldl

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    (List.range n).foldl (fun acc x => acc + c * f x) 0
      = c * (List.range n).foldl (fun acc x => acc + f x) 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [range_succ_foldl, range_succ_foldl, ih, Int.mul_add]
