-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.stepAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:53:10.809668+00:00
-- url     : https://prove2.me/submissions/256bd137-e36d-462d-bf06-4142305a53b4

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Theorems.hex_50.hex_68.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_stepAdjG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution : StepAdj := by
  intro E _ O cj hcj hO r Z₁ Z₂ hu₁ hu₂ _ _
  exact stepAdjG E O cj hcj hO r Z₁ Z₂ hu₁ hu₂
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
