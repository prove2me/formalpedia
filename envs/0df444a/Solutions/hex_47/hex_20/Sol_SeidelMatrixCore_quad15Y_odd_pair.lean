-- Prove2me | solution 1 for SeidelMatrixCore.quad15Y_odd_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:02:42.94828+00:00
-- url     : https://prove2.me/submissions/200c7771-f443-4063-b595-810a9521a59c

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
import Theorems.hex_85.hex_46.Thm_SeidelMatrixCore_quad15Y_succ_succ

open SeidelMatrixCore

theorem solution (m : Nat) :
    quad15Y (m + 1) % 2 = 1 ∧ quad15Y (m + 2) % 2 = 1 := by
  induction m with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have hrec : quad15Y (j + 1 + 2) = -quad15Y (j + 2) - 4 * quad15Y (j + 1) :=
      quad15Y_succ_succ (j + 1)
    rw [hrec]
    omega
