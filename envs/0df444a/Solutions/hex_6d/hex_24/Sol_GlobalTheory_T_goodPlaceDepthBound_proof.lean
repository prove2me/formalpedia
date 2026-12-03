-- Prove2me | solution 1 for GlobalTheory.T.goodPlaceDepthBound_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:19.272899+00:00
-- url     : https://prove2.me/submissions/08c82a77-f60a-4a62-8b9d-523b447eca96

import Mathlib
import Definitions.hex_2b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPlaceDepthBoundProof
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_cf.hex_52.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPlaceDepthBoundProofStatement
import Theorems.hex_c1.hex_12.Thm_GlobalTheory_GoodDepth_nuGood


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
theorem _root_.solution : NuGoodSt := by
  first | exact @GlobalTheory.GoodDepth.nuGood | exact GlobalTheory.GoodDepth.nuGood | (intros; apply GlobalTheory.GoodDepth.nuGood <;> assumption)
end _root_.GlobalTheory.T
