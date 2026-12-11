-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:44:49.701953+00:00
-- url     : https://prove2.me/submissions/5c7fc77a-70d3-4cb3-a25b-b0b1abd15c1e

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_59.hex_5c.Thm_YoungMultichainReciprocity_choose_zero

open YoungMultichainReciprocity

theorem solution (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change choose m 0 + choose m 1 = m + 1
    rw [choose_zero, ih]
    omega
