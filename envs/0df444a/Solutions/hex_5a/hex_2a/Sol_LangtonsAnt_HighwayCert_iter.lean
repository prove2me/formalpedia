-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.iter
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:30.302088+00:00
-- url     : https://prove2.me/submissions/71e49d55-bd52-4c21-ad11-a52ddf08da04

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway

open LangtonsAnt in
theorem solution {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ)
    (hQ : 0 < Q) : ∀ (m i : Nat), (run (i + Q * m) τ).pos = (run i τ).pos + Cell.nsmul m w
| 0, i => by rw [Nat.mul_zero, Nat.add_zero, Cell.add_nsmul_zero]
  | m + 1, i => by
    have e : i + Q * (m + 1) = (i + Q * m) + Q := by rw [Nat.mul_succ]; omega
    rw [e, c.highway hQ (i + Q * m), solution c hQ m i, Cell.nsmul_succ, Cell.add_right_comm]
