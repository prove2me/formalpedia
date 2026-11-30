-- Prove2me | solution 1 for GlobalTheory.T.average_membership
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:19:54.805478+00:00
-- url     : https://prove2.me/submissions/6dd040cf-e408-401c-9e99-ec316aa04a05

import Mathlib
import Definitions.hex_da.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageMembership
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_0f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageMembershipStatement
import Theorems.hex_6f.hex_69.Thm_GlobalTheory_CompanionTheory_EisMirGen_avgMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AvgMem := by
  first | exact @GlobalTheory.CompanionTheory.EisMirGen.avgMem | exact GlobalTheory.CompanionTheory.EisMirGen.avgMem | (intros; apply GlobalTheory.CompanionTheory.EisMirGen.avgMem <;> assumption)
end _root_.GlobalTheory.T
