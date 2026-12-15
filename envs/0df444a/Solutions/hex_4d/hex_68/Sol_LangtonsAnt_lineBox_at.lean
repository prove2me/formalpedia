-- Prove2me | solution 1 for LangtonsAnt.lineBox_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:31.243135+00:00
-- url     : https://prove2.me/submissions/95f278d5-7ffa-4ff3-828e-3cb84d5064ca

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
import Theorems.hex_31.hex_cd.Thm_LangtonsAnt_moveBy_lin

open LangtonsAnt in
theorem solution (k : Nat) (us : List Use) (ν : Nat → Nat) {cs : List Spec}
    (h : usesOk k us cs = true) (cells : List Cell) :
    boxAt (lineBox k us cs cells) ν = cells.map (moveBy (useNu us ν) cs) := by
  unfold boxAt lineBox
  rw [List.map_map]
  exact List.map_congr_left (fun z _ => (moveBy_lin k us ν cs h z).symm)
