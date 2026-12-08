-- Prove2me | solution 1 for SeidelMatrixCore.quad15Z_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:06:01.738486+00:00
-- url     : https://prove2.me/submissions/c95d82c0-e0ab-4bc6-b5ff-89373927345a

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
import Theorems.hex_47.hex_20.Thm_SeidelMatrixCore_quad15Y_odd_pair

open SeidelMatrixCore

theorem solution (k : Nat) :
    quad15Z k % 2 = 1 := by
  unfold quad15Z
  have h1 : quad15Y (k + 1) % 2 = 1 := (quad15Y_odd_pair k).1
  omega
