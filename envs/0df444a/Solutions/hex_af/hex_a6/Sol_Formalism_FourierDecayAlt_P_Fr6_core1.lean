-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.core1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:34:28.849564+00:00
-- url     : https://prove2.me/submissions/a101b4ab-260e-4743-814f-a8ad91eeb990

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {B : Type} [Ring B] [Algebra ℂ B]
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution (D : ℂ) (F τY τa sY sa T Ta Tai la : B)
    (h1 : F * τY = T * F) (h2 : F * τa = Ta * F) (h3 : F * sa = Ta * la * F)
    (hc : T * Ta = Ta * T) (hi : Tai * Ta = 1)
    (rtt : D • (τY * sa - sa * τY) = τY * sa - τa * sY) :
    D • (T * la * F - la * T * F) = T * la * F - F * sY := by
  have a1 : F * (τY * sa) = Ta * (T * la * F) := by
    rw [← mul_assoc, h1, mul_assoc, h3]; simp only [← mul_assoc]; rw [hc]
  have a2 : F * (sa * τY) = Ta * (la * T * F) := by
    rw [← mul_assoc, h3, mul_assoc, h1]; simp only [mul_assoc]
  have a3 : F * (τa * sY) = Ta * (F * sY) := by rw [← mul_assoc, h2, mul_assoc]
  have e : Ta * (D • (T * la * F - la * T * F)) = Ta * (T * la * F - F * sY) := by
    rw [mul_smul_comm, mul_sub, mul_sub, ← a1, ← a2, ← a3, ← mul_sub, ← mul_sub, ← mul_smul_comm, rtt]
  have := congrArg (Tai * ·) e
  simpa only [← mul_assoc, hi, one_mul] using this
end Formalism.FourierDecayAlt.P.Fr6
