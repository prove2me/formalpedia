-- Prove2me | solution 1 for KSumFreeDilatesSharp.initWith_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:19:36.707264+00:00
-- url     : https://prove2.me/submissions/9641b64b-cd69-4d88-89c4-32b994862a9b

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution (d : Nat) : ∀ (xs : List Nat), (initWith d xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp [initWith, solution x xs]
