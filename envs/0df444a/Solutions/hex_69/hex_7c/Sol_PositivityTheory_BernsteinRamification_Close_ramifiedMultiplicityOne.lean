-- Prove2me | solution 1 for PositivityTheory.BernsteinRamification.Close.ramifiedMultiplicityOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:28:23.365482+00:00
-- url     : https://prove2.me/submissions/02177ee5-1df3-423a-8a6b-4220852ce569

import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Theorems.hex_a0.hex_b2.Thm_PositivityTheory_BernsteinRamification_ramifiedMultiplicityOne_of_geometricFiltration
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
theorem _root_.solution : PositivityTheory.ThKG.Loc.RamifiedMultiplicityOne :=
  PositivityTheory.BernsteinRamification.ramifiedMultiplicityOne_of_geometricFiltration PositivityTheory.Geo.geometricLemmaFiltration
end PositivityTheory.BernsteinRamification.Close
