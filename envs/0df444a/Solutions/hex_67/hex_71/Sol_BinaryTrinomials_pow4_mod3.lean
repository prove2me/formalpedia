-- Prove2me | solution 1 for BinaryTrinomials.pow4_mod3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:11:51.962941+00:00
-- url     : https://prove2.me/submissions/7a8ae101-6f8a-420a-bec5-5f836f6ae40f

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pow4
    omega
