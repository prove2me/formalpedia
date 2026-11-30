-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.bRaw_headCols_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:49:36.336948+00:00
-- url     : https://prove2.me/submissions/b857d881-806c-4b62-923a-63fbe60d9c0e

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_8f.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mem_headCols
import Theorems.hex_c9.hex_98.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cjT_mulVec_coe
import Theorems.hex_7d.hex_90.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_cjT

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
theorem _root_.solution (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (y : Fin (r + 1) → O) {y' : Fin (r + 1) → O} (hy : y' ∈ headCols (cjT O cj hO Z)) :
    bRaw O cj Z y y' ∈ O := by
  obtain ⟨w, -, rfl⟩ := mem_headCols hy
  rw [bRaw_cjT O cj hcj Z hu y _ (fun a => (w a : E)) (fun b => cjT_mulVec_coe O cj hO Z w b)]
  exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (hO _ (w a).2) (y a).2
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
