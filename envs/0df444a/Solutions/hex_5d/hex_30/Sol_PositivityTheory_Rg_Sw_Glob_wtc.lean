-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.wtc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:58:55.881628+00:00
-- url     : https://prove2.me/submissions/159c7c34-0ba8-4b81-93ef-158f55ff955e

import Definitions.hex_23.hex_85.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilThetaConvergence_WeilThetaConvergenceOfSiegelSet
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
import Definitions.hex_28.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Wtc
import Theorems.hex_2b.hex_5b.Thm_GlobalTheory_CompanionTheory_SiegelRed_siegelCore
import Theorems.hex_fd.hex_c3.Thm_GlobalTheory_CompanionTheory_WTC_weilThetaConvergence_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : GlobalTheory.Published.WeilThetaConvergence := GlobalTheory.CompanionTheory.WTC.weilThetaConvergence_of_core GlobalTheory.CompanionTheory.SiegelRed.siegelCore
end PositivityTheory.Rg.Sw.Glob
