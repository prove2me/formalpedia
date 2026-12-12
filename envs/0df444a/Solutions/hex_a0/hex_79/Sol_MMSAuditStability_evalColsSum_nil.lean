-- Prove2me | solution 1 for MMSAuditStability.evalColsSum_nil
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:34:01.553878+00:00
-- url     : https://prove2.me/submissions/2e78e9e2-2501-40ef-b79b-55c56b7d042b

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_11.hex_b0.Thm_MMSAuditStability_evalHomSubst_nil

open MMSAuditStability

theorem solution (x y aw bw : Int) (dw k m : Nat) :
    evalColsSum x y aw bw dw [] k m = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ s ih =>
    unfold evalColsSum
    change evalHomSubst aw bw dw [] * (y ^ s) + x * evalColsSum x y aw bw dw [] (k + 1) s = 0
    rw [ih (k + 1), evalHomSubst_nil, Int.zero_mul, Int.mul_zero]; rfl
