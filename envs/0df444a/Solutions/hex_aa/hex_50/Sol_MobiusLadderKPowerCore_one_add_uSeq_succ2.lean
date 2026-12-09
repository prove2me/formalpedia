-- Prove2me | solution 1 for MobiusLadderKPowerCore.one_add_uSeq_succ2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:26:47.858943+00:00
-- url     : https://prove2.me/submissions/4afc0176-85b8-46a9-b0a9-9d32d6361431

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_5d.hex_8d.Thm_MobiusLadderKPowerCore_one_sub_uSeq
import Theorems.hex_f1.hex_23.Thm_MobiusLadderKPowerCore_uSeq_pell_lucas

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    1 + uSeq (m + 2) = altSign m * pellLucas (m + 1) * (pellShift (m + 1) - 6 * pell (m + 1)) := by
  have hRec : uSeq (m + 2) = -6 * uSeq (m + 1) - uSeq m := rfl
  have hU1 := (uSeq_pell_lucas m).2
  have h1mU := one_sub_uSeq m
  rw [hRec]
  have hStep : 1 + (-6 * uSeq (m + 1) - uSeq m) = (1 - uSeq m) - 6 * uSeq (m + 1) := by omega
  rw [hStep, h1mU, hU1]
  have h6 :
      6 * (altSign m * pellLucas (m + 1) * pell (m + 1))
      = altSign m * pellLucas (m + 1) * (6 * pell (m + 1)) := by
    rw [Int.mul_left_comm 6 (altSign m * pellLucas (m + 1)) _]
  rw [h6, ← Int.mul_sub]
