-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.tau_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:24.415626+00:00
-- url     : https://prove2.me/submissions/cc53ad36-f608-4bfd-ad5e-3fe9dc45a967

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_c8.hex_27.Thm_Formalism_FourierDecayAlt_P_Fr6_matrix2_congr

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
theorem _root_.solution (D : ℂ) (hD1 : D - 1 ≠ 0) (zi zbi G la F τ s T : B)
    (hτ : F * τ = T * F) (hTzi : T * zi = zi * T) (hTw : T * (zbi * G) = zbi * G * T)
    (hcore : D • (T * la * F - la * T * F) = T * la * F - F * s) :
    (!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) *
        (!![F, 0; 0, F] * ((D - 1)⁻¹ • !![D • τ, 0; -s, (D - 1) • τ])) =
      !![T, 0; 0, T] * (!![(D / (D - 1)) • 1, 0; 0, 1] *
        ((!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) * !![F, 0; 0, F])) := by
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty]
  refine matrix2_congr ?_ ?_ ?_ ?_
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) ((D - 1)⁻¹ * D) • (zi * hτ) - ((D - 1)⁻¹ * D) • (hTzi * F)
  · simp
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) ((D - 1)⁻¹ * D) • (zbi * G * la * hτ) - (hTw * la * F) - (D - 1)⁻¹ • (zbi * G * hcore)
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) (zbi * G * hτ) - (hTw * F)
end Formalism.FourierDecayAlt.P.Fr6
