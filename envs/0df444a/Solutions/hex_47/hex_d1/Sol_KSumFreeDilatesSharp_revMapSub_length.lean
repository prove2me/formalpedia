-- Prove2me | solution 1 for KSumFreeDilatesSharp.revMapSub_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:19:48.108245+00:00
-- url     : https://prove2.me/submissions/a4ab4976-ba49-4e56-8f15-c09f9e5a138d

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution (twoS : Nat) : ∀ (xs : List Nat), (revMapSub twoS xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp [revMapSub, solution twoS xs]
