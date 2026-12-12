-- Prove2me | solution 1 for BraidLogConcavityCore.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:06:46.882067+00:00
-- url     : https://prove2.me/submissions/ea174bdb-7800-4860-8fd9-b64b4d7b4c31

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (f g : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    unfold sumRange
    rw [solution f g n]
    omega
