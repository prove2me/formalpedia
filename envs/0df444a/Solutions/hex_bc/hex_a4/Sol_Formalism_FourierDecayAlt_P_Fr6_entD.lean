-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.entD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:33:29.767581+00:00
-- url     : https://prove2.me/submissions/cb5ede5f-e268-4753-8a97-546a892144c0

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
theorem _root_.solution (w la l η T liftZP_unit : B)
    (c1 : la * T = T * (la + η)) (c3 : (l + η) * la = (la + η) * l) (hTw : T * w = w * T)
    (hE : liftZP_unit * w = w * (l + η)) :
    w * la * T * l = T * (liftZP_unit * (w * la)) := by
  linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) w * c1 * l - T * hE * la - hTw * (l + η) * la - w * T * c3
end Formalism.FourierDecayAlt.P.Fr6
