-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.core2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:34:29.434942+00:00
-- url     : https://prove2.me/submissions/4b085431-071f-4924-a7f6-c72d8472b646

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
theorem _root_.solution (D : ℂ) (F Fi T la l : B) (hF : F * Fi = 1)
    (h : D • (T * la * F - la * T * F) = T * la * F - T * l * F) :
    D • (T * la - la * T) = T * la - T * l := by
  have := congrArg (· * Fi) h
  simp only [sub_mul, smul_mul_assoc, mul_assoc, hF, mul_one] at this
  simpa only [mul_assoc] using this
end Formalism.FourierDecayAlt.P.Fr6
