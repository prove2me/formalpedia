-- Prove2me | solution 1 for LangtonsAnt.moveCell_eq_mv
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:01.274602+00:00
-- url     : https://prove2.me/submissions/b0c7a853-0695-4eed-ac1c-f13c165e9282

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

open LangtonsAnt in
theorem solution (d : Drift) (s : Int) (n : Nat) (z : Cell) (f : Bool)
    (hf : f = decide (s ≤ d.lev z)) : moveCell d.lvl s n z = mv f n d z := by
  unfold moveCell
  by_cases h : s ≤ d.lev z
  · have h' : ¬ d.lvl.lev z < s := by
      show ¬ d.lev z < s
      omega
    rw [if_neg h', hf, decide_eq_true h]
    rfl
  · have h' : d.lvl.lev z < s := by
      show d.lev z < s
      omega
    rw [if_pos h', hf, decide_eq_false h]
    rfl
