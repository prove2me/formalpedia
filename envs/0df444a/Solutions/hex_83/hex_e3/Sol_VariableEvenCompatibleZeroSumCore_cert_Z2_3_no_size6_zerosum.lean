-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.cert_Z2_3_no_size6_zerosum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:35:17.690145+00:00
-- url     : https://prove2.me/submissions/194d58f3-5db2-45dd-85b1-2a510a578bfe

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution :
    ∀ a b : Fin 8, a ≠ b →
      ((List.finRange 8).filter (fun x => x ≠ a ∧ x ≠ b)).foldl
        (fun acc x => Nat.xor acc x.val) 0 ≠ 0 := by
  decide
