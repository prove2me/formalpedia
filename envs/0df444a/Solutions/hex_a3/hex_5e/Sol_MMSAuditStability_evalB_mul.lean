-- Prove2me | solution 1 for MMSAuditStability.evalB_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:31:36.469509+00:00
-- url     : https://prove2.me/submissions/8cfea4d1-a7af-44d8-980e-28ae84437d5a

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_32.hex_5b.Thm_MMSAuditStability_evalB_add
import Theorems.hex_40.hex_00.Thm_MMSAuditStability_evalB_mulU

open MMSAuditStability

theorem solution (u w : Int) (P Q : BPoly) :
    evalB u w (bMul P Q) = evalB u w P * evalB u w Q := by
  induction P with
  | nil => change 0 = 0 * evalB u w Q; exact (Int.zero_mul _).symm
  | cons r rs ih =>
    change evalB u w (bAdd (bMulU r Q) ([] :: bMul rs Q))
           = (evalP u r + w * evalB u w rs) * evalB u w Q
    rw [evalB_add, evalB_mulU]
    change evalP u r * evalB u w Q + (0 + w * evalB u w (bMul rs Q))
           = (evalP u r + w * evalB u w rs) * evalB u w Q
    rw [ih, Int.add_mul, Int.mul_assoc]; omega
