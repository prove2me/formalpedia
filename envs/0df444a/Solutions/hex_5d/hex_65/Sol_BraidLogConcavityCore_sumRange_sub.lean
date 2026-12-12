-- Prove2me | solution 1 for BraidLogConcavityCore.sumRange_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:07:03.512988+00:00
-- url     : https://prove2.me/submissions/808fd8cb-42c3-4e0d-b256-5fd52b150b12

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (f g : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => f i - g i) n = sumRange f n - sumRange g n
  | 0 => rfl
  | n + 1 => by
    unfold sumRange
    rw [solution f g n]
    omega
