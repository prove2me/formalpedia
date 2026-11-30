-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_13_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:31:42.632213+00:00
-- url     : https://prove2.me/submissions/63c81153-0e24-40fa-b50a-beaf268a516d

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_e1.hex_e2.Def_OAIQ050L001
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_4a.hex_3f.Thm_OAI_Laughlin_Certificate_computeLDL_13_1_6_s50
import Theorems.hex_1a.hex_c5.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_0_s50
import Theorems.hex_ba.hex_39.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_1_s50
import Theorems.hex_53.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_2_s50
import Theorems.hex_3d.hex_f1.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_3_s50
import Theorems.hex_5d.hex_68.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_4_s50
import Theorems.hex_8e.hex_f6.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_5_s50
import Theorems.hex_3a.hex_6b.Thm_OAI_Laughlin_Certificate_computeLDL_13_2_6_s50
import Theorems.hex_1c.hex_32.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_0_s50
import Theorems.hex_3c.hex_05.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_1_s50
import Theorems.hex_a3.hex_1c.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_2_s50
import Theorems.hex_e6.hex_e6.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_3_s50
import Theorems.hex_54.hex_c7.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_4_s50
import Theorems.hex_43.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_5_s50
import Theorems.hex_78.hex_6f.Thm_OAI_Laughlin_Certificate_computeLDL_13_3_6_s50
import Theorems.hex_bb.hex_52.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_0_s50
import Theorems.hex_3e.hex_4f.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_1_s50
import Theorems.hex_c8.hex_45.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_2_s50
import Theorems.hex_14.hex_d0.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_3_s50
import Theorems.hex_5e.hex_40.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_4_s50
import Theorems.hex_e9.hex_be.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_5_s50
import Theorems.hex_48.hex_61.Thm_OAI_Laughlin_Certificate_computeLDL_13_4_6_s50
import Theorems.hex_31.hex_34.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_0_s50
import Theorems.hex_6b.hex_bd.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_1_s50
import Theorems.hex_db.hex_98.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_2_s50
import Theorems.hex_d9.hex_f5.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_3_s50
import Theorems.hex_72.hex_5b.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_4_s50
import Theorems.hex_3a.hex_66.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_5_s50
import Theorems.hex_96.hex_37.Thm_OAI_Laughlin_Certificate_computeLDL_13_5_6_s50
import Theorems.hex_61.hex_da.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_0_s50
import Theorems.hex_3b.hex_1c.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_1_s50
import Theorems.hex_47.hex_08.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_2_s50
import Theorems.hex_8b.hex_13.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_3_s50
import Theorems.hex_ad.hex_6e.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_4_s50
import Theorems.hex_4f.hex_ec.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_5_s50
import Theorems.hex_6f.hex_9f.Thm_OAI_Laughlin_Certificate_computeLDL_13_6_6_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_MatrixCompute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate.MatrixCompute

open scoped BigOperators

theorem middle_apply (D : ℕ) (Y : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    middle D Y i j =
      (if i = j then ((if copyLabel i = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D i else 0) -
        copyWeight D i * Y i j * copyWeight D j := by
  simp only [middle, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]

theorem compressed_apply (D : ℕ) (Y Z : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    compressed D Y Z i j =
      ∑ k, (∑ l, Z i l *
        ((if l = k then ((if copyLabel l = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D l else 0) -
          copyWeight D l * Y l k * copyWeight D k)) * Z k j := by
  simp only [compressed, Matrix.mul_apply, middle_apply]

theorem ldl_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (i j : Fin n) :
    (L * Matrix.diagonal d * L.transpose) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

end Laughlin.Certificate.MatrixCompute

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_13_0_0 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 0 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_1 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 1 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_2 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 2 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_3 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 3 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_4 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 4 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_5 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 5 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_0_6 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 0 6 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_13_1_0 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 0 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_1_1 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 1 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_1_2 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 2 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_1_3 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 3 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_1_4 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 4 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_13_1_5 : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 1 5 =
    (lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_13_s50_oai : MatrixCompute.compressed 13 candidateY_13 candidateZ_13 =
    lower_13 * Matrix.diagonal pivots_13 * lower_13.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_13_0_0
  · exact computeLDL_13_0_1
  · exact computeLDL_13_0_2
  · exact computeLDL_13_0_3
  · exact computeLDL_13_0_4
  · exact computeLDL_13_0_5
  · exact computeLDL_13_0_6
  · exact computeLDL_13_1_0
  · exact computeLDL_13_1_1
  · exact computeLDL_13_1_2
  · exact computeLDL_13_1_3
  · exact computeLDL_13_1_4
  · exact computeLDL_13_1_5
  · exact computeLDL_13_1_6_s50
  · exact computeLDL_13_2_0_s50
  · exact computeLDL_13_2_1_s50
  · exact computeLDL_13_2_2_s50
  · exact computeLDL_13_2_3_s50
  · exact computeLDL_13_2_4_s50
  · exact computeLDL_13_2_5_s50
  · exact computeLDL_13_2_6_s50
  · exact computeLDL_13_3_0_s50
  · exact computeLDL_13_3_1_s50
  · exact computeLDL_13_3_2_s50
  · exact computeLDL_13_3_3_s50
  · exact computeLDL_13_3_4_s50
  · exact computeLDL_13_3_5_s50
  · exact computeLDL_13_3_6_s50
  · exact computeLDL_13_4_0_s50
  · exact computeLDL_13_4_1_s50
  · exact computeLDL_13_4_2_s50
  · exact computeLDL_13_4_3_s50
  · exact computeLDL_13_4_4_s50
  · exact computeLDL_13_4_5_s50
  · exact computeLDL_13_4_6_s50
  · exact computeLDL_13_5_0_s50
  · exact computeLDL_13_5_1_s50
  · exact computeLDL_13_5_2_s50
  · exact computeLDL_13_5_3_s50
  · exact computeLDL_13_5_4_s50
  · exact computeLDL_13_5_5_s50
  · exact computeLDL_13_5_6_s50
  · exact computeLDL_13_6_0_s50
  · exact computeLDL_13_6_1_s50
  · exact computeLDL_13_6_2_s50
  · exact computeLDL_13_6_3_s50
  · exact computeLDL_13_6_4_s50
  · exact computeLDL_13_6_5_s50
  · exact computeLDL_13_6_6_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_13_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_13_s50_oai
