-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.algAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:59.922921+00:00
-- url     : https://prove2.me/submissions/f1f575ed-5725-4974-8e60-23c9bb9f6604

import Definitions.hex_3a.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_PairGSteps
import Definitions.hex_79.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Definitions.hex_3f.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_StepsL
import Definitions.hex_d2.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LiftRepMem
import Definitions.hex_9b.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleG
import Theorems.hex_90.hex_2e.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_stepInj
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (h : StepPairG) : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.AlgAll := by
  intro E _ O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hrel hG₁ hG₂
  rw [h E O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hrel hG₁ hG₂]
  exact Nat.card_congr (Equiv.ofBijective _
    ⟨stepInj E O cj hcj hO r Z₁ Z₂ hu₁ hu₂, stepAdjG E O cj hcj hO r Z₁ Z₂ hu₁ hu₂⟩)
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
