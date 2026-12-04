-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:04:07.8179+00:00
-- url     : https://prove2.me/submissions/efab168c-bec1-46a2-a5bd-8a1c0215608b

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {b bi : A} (hb : star b = b) (h1 : b * bi = 1) (h2 : bi * b = 1) : star bi = bi := by
  have hsb : star bi * b = 1 := by
    calc star bi * b = star bi * star b := by rw [hb]
      _ = star (b * bi) := (star_mul b bi).symm
      _ = 1 := by rw [h1, star_one]
  calc star bi = star bi * (b * bi) := by rw [h1, mul_one]
    _ = bi := by rw [← mul_assoc, hsb, one_mul]
end Formalism.FourierDecayAlt.P.CutSE
