-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.kap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:03:09.454224+00:00
-- url     : https://prove2.me/submissions/b3cccd9b-1ef5-42df-b771-b20636ce13d4

import Definitions.hex_3a.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_PairGSteps
import Definitions.hex_79.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Definitions.hex_3f.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_StepsL
import Definitions.hex_d2.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LiftRepMem
import Definitions.hex_9b.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleG
import Theorems.hex_21.hex_d1.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_kap_mul_det
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu₁ : IsUnit (Z₁.map O.subtype).det)
    (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (hrel : ((Z₁.map O.subtype).submatrix Fin.castSucc Fin.castSucc).det * (Z₂.map O.subtype).det =
      ((Z₂.map O.subtype).submatrix Fin.castSucc Fin.castSucc).det * (Z₁.map O.subtype).det) :
    kap O Z₂ = kap O Z₁ := by
  have h1 := kap_mul_det O Z₁ hu₁
  have h2 := kap_mul_det O Z₂ hu₂
  rw [← h1, ← h2] at hrel
  apply (hu₁.mul hu₂).mul_right_cancel
  linear_combination -hrel
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
