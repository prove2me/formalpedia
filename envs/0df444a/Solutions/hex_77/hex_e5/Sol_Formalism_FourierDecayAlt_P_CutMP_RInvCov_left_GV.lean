-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCov.left_GV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:54:19.794009+00:00
-- url     : https://prove2.me/submissions/0f7816be-60c7-451d-959f-19ed004b3774

import Definitions.hex_fb.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCov
import Definitions.hex_91.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvMain
import Theorems.hex_bf.hex_e8.Thm_Formalism_FourierDecayAlt_P_B5_inSS_left
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_21.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_inv
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_56.hex_bb.Thm_P2M_PI_MirrorSection__uh_inv_11c75eae1df9
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.RInvCov
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCov
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {p : SS k r} (hp : D.inSS p) :
    (Matrix.of p.1.1 : Mat k r)⁻¹ * (Matrix.of p.1.2)⁻¹ ∈ GV k r := by
  have := WeylGroupFacts.uh_inv (Formalism.FourierDecayAlt.P.B5.inSS_left D hp)
  rwa [Matrix.mul_inv_rev] at this
end Formalism.FourierDecayAlt.P.CutMP.RInvCov
