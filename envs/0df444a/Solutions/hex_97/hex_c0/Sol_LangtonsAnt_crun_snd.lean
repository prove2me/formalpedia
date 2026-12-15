-- Prove2me | solution 1 for LangtonsAnt.crun_snd
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:02.160403+00:00
-- url     : https://prove2.me/submissions/81b1aa92-9593-4d1c-9203-27f211d04484

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (c : CSt), (crun n c).2 = posList n c.abs
| 0, _ => rfl
  | n + 1, c => by
    show c.pos :: (crun n (cstep c)).2 = c.abs.pos :: posList n (step c.abs)
    rw [solution n (cstep c), abs_cstep]
    rfl
