-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.lamS_cjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:21:11.648729+00:00
-- url     : https://prove2.me/submissions/c132c056-a57c-42ab-b3d0-798de4692c95

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_b9.hex_d3.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_lamStarC_mulVec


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
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (y' : Fin (r + 1) → O) (w : Fin (r + 1) → E)
    (hy' : ∀ b, (y' b : E) = ∑ a, cj ((Z.map O.subtype) a b) * w a) :
    lamS O cj Z y' = w (Fin.last r) := by
  unfold lamS
  have h1 : (fun b => (y' b : E)) = fun b => ∑ a, cj ((Z.map O.subtype) a b) * w a := funext hy'
  rw [h1]
  exact lamStarC_mulVec (cj := cj) _ hu w
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
