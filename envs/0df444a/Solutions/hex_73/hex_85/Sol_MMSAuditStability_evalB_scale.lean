-- Prove2me | solution 1 for MMSAuditStability.evalB_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:31:03.495566+00:00
-- url     : https://prove2.me/submissions/dd8437f1-b508-4640-8332-7df54d362b8c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_e7.hex_3a.Thm_MMSAuditStability_evalP_scale

open MMSAuditStability

theorem solution (u w c : Int) (P : BPoly) :
    evalB u w (bScale c P) = c * evalB u w P := by
  induction P with
  | nil => change 0 = c * 0; exact (Int.mul_zero c).symm
  | cons r rs ih =>
    change evalP u (polyScale c r) + w * evalB u w (bScale c rs) = c * (evalP u r + w * evalB u w rs)
    rw [evalP_scale, ih, Int.mul_add, Int.mul_left_comm w c (evalB u w rs)]
