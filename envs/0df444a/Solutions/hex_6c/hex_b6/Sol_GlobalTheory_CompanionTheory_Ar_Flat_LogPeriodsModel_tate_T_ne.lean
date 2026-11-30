-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.tate_T_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:53:21.29285+00:00
-- url     : https://prove2.me/submissions/6cf6b55b-24b2-4de3-b541-491db900f7e4

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
open Matrix Metric GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
theorem _root_.solution : tate.T 0 ≠ LinearMap.id := by
  intro h
  have := congrFun (LinearMap.congr_fun h ![0, 1]) 0
  simp [tate, mon] at this
end GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
