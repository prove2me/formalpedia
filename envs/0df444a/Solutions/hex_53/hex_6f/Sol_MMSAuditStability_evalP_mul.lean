-- Prove2me | solution 1 for MMSAuditStability.evalP_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:24:56.219388+00:00
-- url     : https://prove2.me/submissions/940bbbea-7bd4-4412-97b0-2312bdbf358c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_94.hex_a2.Thm_MMSAuditStability_evalP_add
import Theorems.hex_e7.hex_3a.Thm_MMSAuditStability_evalP_scale

open MMSAuditStability

theorem solution (x : Int) (p q : List Int) :
    evalP x (polyMul p q) = evalP x p * evalP x q := by
  induction p with
  | nil => change 0 = 0 * evalP x q; exact (Int.zero_mul _).symm
  | cons a as ih =>
    change evalP x (polyAdd (polyScale a q) (0 :: polyMul as q))
           = (a + x * evalP x as) * evalP x q
    rw [evalP_add, evalP_scale]
    change a * evalP x q + (0 + x * evalP x (polyMul as q))
           = (a + x * evalP x as) * evalP x q
    rw [ih, Int.add_mul, Int.mul_assoc]; omega
