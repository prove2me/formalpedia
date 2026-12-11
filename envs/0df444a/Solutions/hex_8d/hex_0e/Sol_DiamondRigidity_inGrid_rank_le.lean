-- Prove2me | solution 1 for DiamondRigidity.inGrid_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:44:09.744696+00:00
-- url     : https://prove2.me/submissions/9e1a4872-9bcd-4221-b802-ffe7fc7dc7d8

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_90.hex_c9.Thm_DiamondRigidity_sumFin_le_of_le

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} {dims : Fin n → Nat} {x : GridPt n}
    (hx : InGrid dims x) : sumFin n x ≤ sumFin n (fun i => dims i - 1) :=
  sumFin_le_of_le (fun i => by have := hx i; omega)
