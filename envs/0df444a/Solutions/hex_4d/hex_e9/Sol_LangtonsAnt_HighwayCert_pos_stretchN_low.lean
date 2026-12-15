-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.pos_stretchN_low
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:17.672173+00:00
-- url     : https://prove2.me/submissions/d3d7be21-3ca5-4479-a2f3-d83dbc574485

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_c6.hex_b3.Thm_LangtonsAnt_HighwayCert_pos_eq
import Theorems.hex_78.hex_2b.Thm_LangtonsAnt_agree_stretchN_low

open LangtonsAnt in
theorem solution {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → L.lev z < s) :
    ∀ j, (run j (stretchN L s n τ)).pos = (run j τ).pos :=
  c.pos_eq hQ (agree_stretchN_low n (c.path 0 hQ) hside)
