-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.gLin_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:58:50.426758+00:00
-- url     : https://prove2.me/submissions/8bbc1de5-82a7-4929-a5be-3210a0412b6a

import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Definitions.hex_79.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec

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
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO
variable (t t' : O) (Za Zb : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
  (hua : IsUnit (Za.map O.subtype).det) (hub : IsUnit (Zb.map O.subtype).det) (hηb : EtaNZD O cj Zb t t')
  (θ : DDc O cj (Za.map O.subtype) t t' →ₗ[O] DDc O cj (Zb.map O.subtype) t t')
include hηb
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (hΓ : ∀ p ∈ GamC' O cj (Za.map O.subtype) t t', (θ p.1, p.2) ∈ GamC' O cj (Zb.map O.subtype) t t')
    (m : MbMod Za) :
    θ (iL O cj hO Za t t' m) = iL O cj hO Zb t t' (gLin O cj hO t t' Za Zb hua hub hηb θ hΓ m) ∧
      lamLQ O Zb hub (gLin O cj hO t t' Za Zb hua hub hηb θ hΓ m) = lamLQ O Za hua m := (g_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose_spec
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
