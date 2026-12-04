-- Prove2me | solution 1 for GlobalTheory.T.HTChartExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:11:51.343948+00:00
-- url     : https://prove2.me/submissions/ca40d3ed-adaf-49ed-9e29-4792a0ac3dcd

import Mathlib
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds
import Mathlib
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_98.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHoldsStatement
import Theorems.hex_ed.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_htChartExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.BT.HTChartExists := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.ChartEx.htChartExists | exact GlobalTheory.CompanionTheory.Ar.BT.ChartEx.htChartExists | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.ChartEx.htChartExists <;> assumption)
end _root_.GlobalTheory.T
