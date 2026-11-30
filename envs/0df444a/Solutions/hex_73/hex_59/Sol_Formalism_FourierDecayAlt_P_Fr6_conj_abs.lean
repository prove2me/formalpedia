-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.conj_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:09.809104+00:00
-- url     : https://prove2.me/submissions/d787eeb7-4248-4004-9e54-af74a6049092

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_68.hex_7a.Thm_Formalism_FourierDecayAlt_P_Fr6_lcancel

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
theorem _root_.solution (G Gi xa xai κ κi l0 β e dd : B)
    (c2 : (l0 + κ * e) * (G * xa) = G * xa * ((l0 + κ * e) + (-β + κ * dd)))
    (hlG : l0 * G = G * (l0 - β)) (hκG : κ * G = G * κ) (heG : e * G = G * e) (hGi : Gi * G = 1)
    (hlx : l0 * xa = xa * l0) (hβx : β * xa = xa * β) (hκx : κ * xa = xa * κ) (hκi : κi * κ = 1)
    (hxi : xai * xa = 1) : xai * e * xa = e + dd := by
  have e1 : G * (κ * (e * xa)) = G * (κ * (xa * (e + dd))) := by
    linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) c2 - hlG * xa - κ * heG * xa - hκG * e * xa - G * hlx + G * hβx
      - G * hκx * (e + dd)
  have e2 := lcancel hκi (lcancel hGi e1)
  rw [mul_assoc, e2, ← mul_assoc, hxi, one_mul]
end Formalism.FourierDecayAlt.P.Fr6
