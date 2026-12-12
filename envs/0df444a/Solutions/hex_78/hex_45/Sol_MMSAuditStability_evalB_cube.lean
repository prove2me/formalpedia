-- Prove2me | solution 1 for MMSAuditStability.evalB_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:33:11.431368+00:00
-- url     : https://prove2.me/submissions/526c2f3c-fd7f-40ee-af12-f50179a5c318

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_a3.hex_5e.Thm_MMSAuditStability_evalB_mul

open MMSAuditStability

theorem solution (u w : Int) (P : BPoly) :
    evalB u w (bCube P) = evalB u w P * (evalB u w P * evalB u w P) := by
  unfold bCube; rw [evalB_mul, evalB_mul]
