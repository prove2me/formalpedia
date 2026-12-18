-- Prove2me | solution 1 for GlobalTheory.PeriodFamily.periodComparison_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:37.270425+00:00
-- url     : https://prove2.me/submissions/7418e650-8baa-4992-bc6d-50405b32bfe8

import Mathlib
import Definitions.hex_fb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonOfGaussManinPeriods
import Definitions.hex_76.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsHolds
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonHolds
import Theorems.hex_db.hex_00.Thm_GlobalTheory_PeriodFamily_gaussManinPeriods_holds
import Theorems.hex_05.hex_0c.Thm_GlobalTheory_PeriodFamily_periodComparison_of_gaussManinPeriods


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.PeriodFamily
theorem _root_.solution : GlobalTheory.Published.PeriodComparison :=
  GlobalTheory.PeriodFamily.periodComparison_of_gaussManinPeriods GlobalTheory.PeriodFamily.gaussManinPeriods_holds
end GlobalTheory.PeriodFamily
