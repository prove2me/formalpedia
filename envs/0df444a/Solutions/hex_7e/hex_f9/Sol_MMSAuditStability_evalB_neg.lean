-- Prove2me | solution 1 for MMSAuditStability.evalB_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:30:29.851836+00:00
-- url     : https://prove2.me/submissions/00ae1935-d715-45a5-b237-a2f7620e531c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_29.hex_bb.Thm_MMSAuditStability_evalP_neg

open MMSAuditStability

theorem solution (u w : Int) (P : BPoly) :
    evalB u w (bNeg P) = -evalB u w P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    change evalP u (polyNeg r) + w * evalB u w (bNeg rs) = -(evalP u r + w * evalB u w rs)
    rw [evalP_neg, ih, Int.mul_neg]; omega
