-- Prove2me | solution 1 for PositivityTheory.BernsteinRamification.Close.finSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:35:20.898712+00:00
-- url     : https://prove2.me/submissions/2a4b7d23-612e-4814-9d2b-202eb2c46c13

import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Theorems.hex_d3.hex_ce.Thm_PositivityTheory_BernsteinRamification_finSplit_of_geo
import Theorems.hex_3e.hex_bb.Thm_PositivityTheory_Geo_geometricLemmaFiltration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.BernsteinRamification PositivityTheory.BernsteinRamification.Close
namespace PositivityTheory.BernsteinRamification.Close
theorem _root_.solution : PositivityTheory.ThK.FinSplit :=
  PositivityTheory.BernsteinRamification.finSplit_of_geo PositivityTheory.Geo.geometricLemmaFiltration
end PositivityTheory.BernsteinRamification.Close
