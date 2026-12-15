-- Prove2me | solution 1 for LangtonsAnt.abs_crunFast
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:01.002116+00:00
-- url     : https://prove2.me/submissions/16a9c9aa-4e51-40d0-9ec0-cf0a59e2985a

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (c : CSt), (crunFast n c).abs = run n c.abs
| 0, _ => rfl
  | n + 1, c => by
    show (crunFast n (cstep c)).abs = run n (step c.abs)
    rw [solution n (cstep c), abs_cstep]
