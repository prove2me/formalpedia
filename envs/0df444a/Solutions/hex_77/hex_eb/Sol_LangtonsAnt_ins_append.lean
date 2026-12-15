-- Prove2me | solution 1 for LangtonsAnt.ins_append
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:06.593645+00:00
-- url     : https://prove2.me/submissions/fba295c8-bc3a-491b-b761-167560050bfb

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany

open LangtonsAnt in
theorem solution (ν : Nat → Nat) : ∀ (a b : List (Nat × Nat)), ins ν (a ++ b) = ins ν a + ins ν b
| [], b => by
    show ins ν b = 0 + ins ν b
    omega
  | x :: a, b => by
    show x.2 * ν x.1 + ins ν (a ++ b) = x.2 * ν x.1 + ins ν a + ins ν b
    rw [solution ν a b]
    omega
