-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.l0_conj_zeta_GG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:13.800255+00:00
-- url     : https://prove2.me/submissions/eaeb24e9-196e-43eb-b767-cf4b8498f44f

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_74.hex_7f.Thm_Formalism_FourierDecayAlt_P_Fr6_zeta_GG_mul_inv
import Theorems.hex_52.hex_0d.Thm_Formalism_FourierDecayAlt_P_Fr6_GG_zeta_mul_inv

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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution (Y : ℂ) : L.l0 Y * (L.ζbi * L.GG) = L.ζbi * L.GG * (L.l0 Y - L.ζb * L.GGi) := by
  have u1 := zeta_GG_mul_inv L
  have u2 := GG_zeta_mul_inv L
  unfold LevelData.l0
  linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) -L.nab_ζbi * L.GG - L.ζbi * L.nab_GG - (Y + 1 / 2) • (u1 - u2) + u2 - L.ζbi_ζb
end Formalism.FourierDecayAlt.P.Fr6
