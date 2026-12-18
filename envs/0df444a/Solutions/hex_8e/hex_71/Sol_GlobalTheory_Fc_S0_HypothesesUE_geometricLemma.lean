-- Prove2me | solution 1 for GlobalTheory.Fc.S0.HypothesesUE.geometricLemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:33:48.595544+00:00
-- url     : https://prove2.me/submissions/c059a34e-c785-492e-b143-e28f0c23dab8

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_f3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodStatementOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.S0
namespace GlobalTheory.Fc.S0
namespace HypothesesUE
theorem _root_.solution (P : HypothesesUE) : GlobalTheory.Published.GeometricLemma :=
  GlobalTheory.geometricLemma_of_filtration P.bernsteinZelevinskyFiniteness P.geometricLemmaFiltration
end HypothesesUE
end GlobalTheory.Fc.S0
