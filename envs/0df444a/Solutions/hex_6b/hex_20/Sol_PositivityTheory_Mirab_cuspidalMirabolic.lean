-- Prove2me | solution 1 for PositivityTheory.Mirab.cuspidalMirabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:17:11.310105+00:00
-- url     : https://prove2.me/submissions/364abaa2-5d4a-45e4-8fba-385f6353d33d

import Definitions.hex_69.hex_37.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_CuspidalRestrictsToInduced
import Definitions.hex_7d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleTransportRep
import Definitions.hex_7d.hex_e5.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_CuspidalMirabolic
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__cuspidalExists_holds_d33b9521d3a6
import Theorems.hex_a0.hex_b2.Thm_PositivityTheory_Mirab_Restr_cuspidalRestrictsToInduced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Mirab
namespace PositivityTheory.Mirab
theorem _root_.solution : GlobalTheory.Published.CuspidalMirabolic :=
  ⟨GlobalTheory.CompanionTheory.Hypotheses₂.cuspidalExists_holds, PositivityTheory.Mirab.Restr.cuspidalRestrictsToInduced⟩
end PositivityTheory.Mirab
