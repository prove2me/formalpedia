-- Prove2me | solution 1 for LateralTheory.E.LIdemLiftPf.LIdemLift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:22.770778+00:00
-- url     : https://prove2.me/submissions/82ce39c1-55f2-49a4-b4c6-e465c15fd245

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Definitions.hex_30.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_LIdemLiftPf
import Theorems.hex_c0.hex_86.Thm_LateralTheory_E_LIdemLiftPf_lRed
import Theorems.hex_e7.hex_a5.Thm_LateralTheory_E_LIdemLiftPf_lFinOfFact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LIdemLiftPf
open Polynomial
namespace LateralTheory.E.LIdemLiftPf
theorem _root_.solution (h1 : LFact) : LateralTheory.E.LChartPf.LIdemLift := by
  intro A _ I _
  exact lRed A I (lFinOfFact A I HenselianRing.jac (h1 A I))
end LateralTheory.E.LIdemLiftPf
