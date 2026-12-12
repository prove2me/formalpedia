-- Prove2me | solution 1 for MMSAuditStability.evalB_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:32:54.849709+00:00
-- url     : https://prove2.me/submissions/d26b42ea-325a-47e2-8120-d2b67dac206d

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_a3.hex_5e.Thm_MMSAuditStability_evalB_mul

open MMSAuditStability

theorem solution (u w : Int) (P : BPoly) :
    evalB u w (bSq P) = evalB u w P * evalB u w P := evalB_mul u w P P
