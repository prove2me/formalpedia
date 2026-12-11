-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:44:33.002395+00:00
-- url     : https://prove2.me/submissions/2cc29d04-dda6-4167-8531-289e969ea0f3

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl
