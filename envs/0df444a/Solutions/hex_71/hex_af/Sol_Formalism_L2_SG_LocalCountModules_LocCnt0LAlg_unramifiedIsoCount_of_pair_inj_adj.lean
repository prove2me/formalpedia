-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.unramifiedIsoCount_of_pair_inj_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:22.735138+00:00
-- url     : https://prove2.me/submissions/4c276f9d-ad8f-4458-a1bb-2e948895424a

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_aa.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_LamStarCMulVec
import Definitions.hex_b6.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LocCnt0LOfTheta
import Definitions.hex_2c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (h1 : StepPair) (hi : StepInj) (h2 : StepAdj) : UnramifiedIsoCountZero := by
  intro E _ O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hd₁ hd₂ hg₁ hg₂
  rw [h1 E O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hd₁ hd₂ hg₁ hg₂]
  exact Nat.card_congr (Equiv.ofBijective _
    ⟨hi E O cj hcj hO r Z₁ Z₂ hu₁ hu₂, h2 E O cj hcj hO r Z₁ Z₂ hu₁ hu₂ hd₁ hd₂⟩)
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
