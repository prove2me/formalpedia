-- Prove2me | solution 1 for GlobalTheory.T.depthTable_goodPrimeLeaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:43:28.161035+00:00
-- url     : https://prove2.me/submissions/36ec15cb-86fa-4f84-bc83-f3b3fcca8796

import Mathlib
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeaf
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeafStatement
import Theorems.hex_70.hex_8a.Thm_GlobalTheory_GoodDepth_leafGood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LeafGoodSt := by
  first | exact @GlobalTheory.GoodDepth.leafGood | exact GlobalTheory.GoodDepth.leafGood | (intros; apply GlobalTheory.GoodDepth.leafGood <;> assumption)
end _root_.GlobalTheory.T
