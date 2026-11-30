-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_22_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:38:42.947426+00:00
-- url     : https://prove2.me/submissions/f8b72f54-ec8a-47e9-9df1-c5daac897f7f

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_e1.hex_e2.Def_OAIQ050L001
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_3f.hex_19.Thm_OAI_Laughlin_Certificate_computeLDL_22_0_10_s50
import Theorems.hex_ac.hex_5d.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_0_s50
import Theorems.hex_a5.hex_1c.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_10_s50
import Theorems.hex_22.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_1_s50
import Theorems.hex_b8.hex_56.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_2_s50
import Theorems.hex_3c.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_3_s50
import Theorems.hex_2a.hex_96.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_4_s50
import Theorems.hex_f3.hex_09.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_5_s50
import Theorems.hex_3c.hex_24.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_6_s50
import Theorems.hex_c1.hex_2f.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_7_s50
import Theorems.hex_c6.hex_55.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_8_s50
import Theorems.hex_6c.hex_08.Thm_OAI_Laughlin_Certificate_computeLDL_22_10_9_s50
import Theorems.hex_7b.hex_35.Thm_OAI_Laughlin_Certificate_computeLDL_22_1_10_s50
import Theorems.hex_ff.hex_02.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_10_s50
import Theorems.hex_0b.hex_8a.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_1_s50
import Theorems.hex_9a.hex_d8.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_2_s50
import Theorems.hex_48.hex_ec.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_3_s50
import Theorems.hex_8b.hex_ee.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_4_s50
import Theorems.hex_29.hex_69.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_5_s50
import Theorems.hex_05.hex_10.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_6_s50
import Theorems.hex_b0.hex_12.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_7_s50
import Theorems.hex_a1.hex_b9.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_8_s50
import Theorems.hex_13.hex_3b.Thm_OAI_Laughlin_Certificate_computeLDL_22_2_9_s50
import Theorems.hex_d3.hex_bf.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_0_s50
import Theorems.hex_01.hex_89.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_10_s50
import Theorems.hex_37.hex_ab.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_1_s50
import Theorems.hex_b0.hex_eb.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_2_s50
import Theorems.hex_8b.hex_33.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_3_s50
import Theorems.hex_45.hex_55.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_4_s50
import Theorems.hex_9b.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_5_s50
import Theorems.hex_44.hex_58.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_6_s50
import Theorems.hex_23.hex_52.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_7_s50
import Theorems.hex_19.hex_a9.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_8_s50
import Theorems.hex_5c.hex_15.Thm_OAI_Laughlin_Certificate_computeLDL_22_3_9_s50
import Theorems.hex_42.hex_9c.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_0_s50
import Theorems.hex_dc.hex_87.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_10_s50
import Theorems.hex_bf.hex_70.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_1_s50
import Theorems.hex_fd.hex_cd.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_2_s50
import Theorems.hex_77.hex_0f.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_3_s50
import Theorems.hex_db.hex_77.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_4_s50
import Theorems.hex_0e.hex_74.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_5_s50
import Theorems.hex_20.hex_18.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_6_s50
import Theorems.hex_45.hex_98.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_7_s50
import Theorems.hex_05.hex_cb.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_8_s50
import Theorems.hex_a3.hex_b6.Thm_OAI_Laughlin_Certificate_computeLDL_22_4_9_s50
import Theorems.hex_5b.hex_cd.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_0_s50
import Theorems.hex_2b.hex_30.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_10_s50
import Theorems.hex_86.hex_80.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_1_s50
import Theorems.hex_33.hex_2c.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_2_s50
import Theorems.hex_be.hex_55.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_3_s50
import Theorems.hex_7b.hex_4c.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_4_s50
import Theorems.hex_ca.hex_df.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_5_s50
import Theorems.hex_1f.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_6_s50
import Theorems.hex_c9.hex_f7.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_7_s50
import Theorems.hex_e8.hex_d7.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_8_s50
import Theorems.hex_94.hex_4b.Thm_OAI_Laughlin_Certificate_computeLDL_22_5_9_s50
import Theorems.hex_69.hex_7b.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_0_s50
import Theorems.hex_81.hex_2b.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_10_s50
import Theorems.hex_1a.hex_14.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_1_s50
import Theorems.hex_b0.hex_82.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_2_s50
import Theorems.hex_0c.hex_14.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_3_s50
import Theorems.hex_8a.hex_32.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_4_s50
import Theorems.hex_4d.hex_e1.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_5_s50
import Theorems.hex_51.hex_69.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_6_s50
import Theorems.hex_e6.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_7_s50
import Theorems.hex_13.hex_53.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_8_s50
import Theorems.hex_42.hex_2d.Thm_OAI_Laughlin_Certificate_computeLDL_22_6_9_s50
import Theorems.hex_69.hex_ff.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_0_s50
import Theorems.hex_c1.hex_37.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_10_s50
import Theorems.hex_df.hex_82.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_1_s50
import Theorems.hex_c7.hex_8d.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_2_s50
import Theorems.hex_af.hex_1f.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_3_s50
import Theorems.hex_b6.hex_1a.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_4_s50
import Theorems.hex_ae.hex_66.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_5_s50
import Theorems.hex_b7.hex_e2.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_6_s50
import Theorems.hex_75.hex_53.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_7_s50
import Theorems.hex_d8.hex_11.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_8_s50
import Theorems.hex_a3.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_22_7_9_s50
import Theorems.hex_bc.hex_62.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_0_s50
import Theorems.hex_91.hex_a4.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_10_s50
import Theorems.hex_bf.hex_88.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_1_s50
import Theorems.hex_a5.hex_c3.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_2_s50
import Theorems.hex_31.hex_4a.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_3_s50
import Theorems.hex_76.hex_d5.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_4_s50
import Theorems.hex_4d.hex_41.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_5_s50
import Theorems.hex_9f.hex_6d.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_6_s50
import Theorems.hex_d7.hex_29.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_7_s50
import Theorems.hex_e7.hex_9f.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_8_s50
import Theorems.hex_25.hex_7b.Thm_OAI_Laughlin_Certificate_computeLDL_22_8_9_s50
import Theorems.hex_5a.hex_71.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_0_s50
import Theorems.hex_ba.hex_42.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_10_s50
import Theorems.hex_db.hex_19.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_1_s50
import Theorems.hex_7b.hex_69.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_2_s50
import Theorems.hex_79.hex_48.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_3_s50
import Theorems.hex_dd.hex_9a.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_4_s50
import Theorems.hex_39.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_5_s50
import Theorems.hex_c4.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_6_s50
import Theorems.hex_b9.hex_2f.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_7_s50
import Theorems.hex_1a.hex_b5.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_8_s50
import Theorems.hex_56.hex_74.Thm_OAI_Laughlin_Certificate_computeLDL_22_9_9_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_22_0_0 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 0 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_1 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 1 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_2 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 2 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_3 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 3 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_4 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 4 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_5 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 5 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_6 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 6 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_7 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 7 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_8 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 8 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_0_9 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 0 9 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 0 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_22_1_0 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 0 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_1 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 1 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_2 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 2 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_3 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 3 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_4 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 4 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_5 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 5 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_6 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 6 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_7 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 7 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_8 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 8 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_22_1_9 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 1 9 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 1 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL02Batch22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_22_2_0 : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 2 0 =
    (lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose) 2 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_22_s50_oai : MatrixCompute.compressed 22 candidateY_22 candidateZ_22 =
    lower_22 * Matrix.diagonal pivots_22 * lower_22.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_22_0_0
  · exact computeLDL_22_0_1
  · exact computeLDL_22_0_2
  · exact computeLDL_22_0_3
  · exact computeLDL_22_0_4
  · exact computeLDL_22_0_5
  · exact computeLDL_22_0_6
  · exact computeLDL_22_0_7
  · exact computeLDL_22_0_8
  · exact computeLDL_22_0_9
  · exact computeLDL_22_0_10_s50
  · exact computeLDL_22_1_0
  · exact computeLDL_22_1_1
  · exact computeLDL_22_1_2
  · exact computeLDL_22_1_3
  · exact computeLDL_22_1_4
  · exact computeLDL_22_1_5
  · exact computeLDL_22_1_6
  · exact computeLDL_22_1_7
  · exact computeLDL_22_1_8
  · exact computeLDL_22_1_9
  · exact computeLDL_22_1_10_s50
  · exact computeLDL_22_2_0
  · exact computeLDL_22_2_1_s50
  · exact computeLDL_22_2_2_s50
  · exact computeLDL_22_2_3_s50
  · exact computeLDL_22_2_4_s50
  · exact computeLDL_22_2_5_s50
  · exact computeLDL_22_2_6_s50
  · exact computeLDL_22_2_7_s50
  · exact computeLDL_22_2_8_s50
  · exact computeLDL_22_2_9_s50
  · exact computeLDL_22_2_10_s50
  · exact computeLDL_22_3_0_s50
  · exact computeLDL_22_3_1_s50
  · exact computeLDL_22_3_2_s50
  · exact computeLDL_22_3_3_s50
  · exact computeLDL_22_3_4_s50
  · exact computeLDL_22_3_5_s50
  · exact computeLDL_22_3_6_s50
  · exact computeLDL_22_3_7_s50
  · exact computeLDL_22_3_8_s50
  · exact computeLDL_22_3_9_s50
  · exact computeLDL_22_3_10_s50
  · exact computeLDL_22_4_0_s50
  · exact computeLDL_22_4_1_s50
  · exact computeLDL_22_4_2_s50
  · exact computeLDL_22_4_3_s50
  · exact computeLDL_22_4_4_s50
  · exact computeLDL_22_4_5_s50
  · exact computeLDL_22_4_6_s50
  · exact computeLDL_22_4_7_s50
  · exact computeLDL_22_4_8_s50
  · exact computeLDL_22_4_9_s50
  · exact computeLDL_22_4_10_s50
  · exact computeLDL_22_5_0_s50
  · exact computeLDL_22_5_1_s50
  · exact computeLDL_22_5_2_s50
  · exact computeLDL_22_5_3_s50
  · exact computeLDL_22_5_4_s50
  · exact computeLDL_22_5_5_s50
  · exact computeLDL_22_5_6_s50
  · exact computeLDL_22_5_7_s50
  · exact computeLDL_22_5_8_s50
  · exact computeLDL_22_5_9_s50
  · exact computeLDL_22_5_10_s50
  · exact computeLDL_22_6_0_s50
  · exact computeLDL_22_6_1_s50
  · exact computeLDL_22_6_2_s50
  · exact computeLDL_22_6_3_s50
  · exact computeLDL_22_6_4_s50
  · exact computeLDL_22_6_5_s50
  · exact computeLDL_22_6_6_s50
  · exact computeLDL_22_6_7_s50
  · exact computeLDL_22_6_8_s50
  · exact computeLDL_22_6_9_s50
  · exact computeLDL_22_6_10_s50
  · exact computeLDL_22_7_0_s50
  · exact computeLDL_22_7_1_s50
  · exact computeLDL_22_7_2_s50
  · exact computeLDL_22_7_3_s50
  · exact computeLDL_22_7_4_s50
  · exact computeLDL_22_7_5_s50
  · exact computeLDL_22_7_6_s50
  · exact computeLDL_22_7_7_s50
  · exact computeLDL_22_7_8_s50
  · exact computeLDL_22_7_9_s50
  · exact computeLDL_22_7_10_s50
  · exact computeLDL_22_8_0_s50
  · exact computeLDL_22_8_1_s50
  · exact computeLDL_22_8_2_s50
  · exact computeLDL_22_8_3_s50
  · exact computeLDL_22_8_4_s50
  · exact computeLDL_22_8_5_s50
  · exact computeLDL_22_8_6_s50
  · exact computeLDL_22_8_7_s50
  · exact computeLDL_22_8_8_s50
  · exact computeLDL_22_8_9_s50
  · exact computeLDL_22_8_10_s50
  · exact computeLDL_22_9_0_s50
  · exact computeLDL_22_9_1_s50
  · exact computeLDL_22_9_2_s50
  · exact computeLDL_22_9_3_s50
  · exact computeLDL_22_9_4_s50
  · exact computeLDL_22_9_5_s50
  · exact computeLDL_22_9_6_s50
  · exact computeLDL_22_9_7_s50
  · exact computeLDL_22_9_8_s50
  · exact computeLDL_22_9_9_s50
  · exact computeLDL_22_9_10_s50
  · exact computeLDL_22_10_0_s50
  · exact computeLDL_22_10_1_s50
  · exact computeLDL_22_10_2_s50
  · exact computeLDL_22_10_3_s50
  · exact computeLDL_22_10_4_s50
  · exact computeLDL_22_10_5_s50
  · exact computeLDL_22_10_6_s50
  · exact computeLDL_22_10_7_s50
  · exact computeLDL_22_10_8_s50
  · exact computeLDL_22_10_9_s50
  · exact computeLDL_22_10_10_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_22_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_22_s50_oai
