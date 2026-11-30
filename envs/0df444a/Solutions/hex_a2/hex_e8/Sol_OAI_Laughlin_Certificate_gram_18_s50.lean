-- Prove2me | solution 1 for OAI.Laughlin.Certificate.gram_18_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T13:12:58.632265+00:00
-- url     : https://prove2.me/submissions/6f506036-3397-4ae2-a167-875917f193e3

import Mathlib
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Theorems.hex_4c.hex_d5.Thm_OAI_Laughlin_Certificate_source_gram_18_11_11_s50
import Theorems.hex_b2.hex_5e.Thm_OAI_Laughlin_Certificate_source_gram_18_11_13_s50
import Theorems.hex_09.hex_15.Thm_OAI_Laughlin_Certificate_source_gram_18_11_15_s50
import Theorems.hex_c5.hex_a8.Thm_OAI_Laughlin_Certificate_source_gram_18_11_17_s50
import Theorems.hex_7c.hex_4f.Thm_OAI_Laughlin_Certificate_source_gram_18_11_1_s50
import Theorems.hex_96.hex_a4.Thm_OAI_Laughlin_Certificate_source_gram_18_11_3_s50
import Theorems.hex_c8.hex_ac.Thm_OAI_Laughlin_Certificate_source_gram_18_11_5_s50
import Theorems.hex_7a.hex_20.Thm_OAI_Laughlin_Certificate_source_gram_18_11_7_s50
import Theorems.hex_c5.hex_7b.Thm_OAI_Laughlin_Certificate_source_gram_18_11_9_s50
import Theorems.hex_3a.hex_00.Thm_OAI_Laughlin_Certificate_source_gram_18_13_11_s50
import Theorems.hex_1f.hex_7c.Thm_OAI_Laughlin_Certificate_source_gram_18_13_13_s50
import Theorems.hex_d7.hex_20.Thm_OAI_Laughlin_Certificate_source_gram_18_13_15_s50
import Theorems.hex_d5.hex_bc.Thm_OAI_Laughlin_Certificate_source_gram_18_13_17_s50
import Theorems.hex_0c.hex_c6.Thm_OAI_Laughlin_Certificate_source_gram_18_13_1_s50
import Theorems.hex_3a.hex_64.Thm_OAI_Laughlin_Certificate_source_gram_18_13_3_s50
import Theorems.hex_14.hex_f2.Thm_OAI_Laughlin_Certificate_source_gram_18_13_5_s50
import Theorems.hex_26.hex_6c.Thm_OAI_Laughlin_Certificate_source_gram_18_13_7_s50
import Theorems.hex_cf.hex_df.Thm_OAI_Laughlin_Certificate_source_gram_18_13_9_s50
import Theorems.hex_0b.hex_81.Thm_OAI_Laughlin_Certificate_source_gram_18_15_11_s50
import Theorems.hex_ff.hex_56.Thm_OAI_Laughlin_Certificate_source_gram_18_15_13_s50
import Theorems.hex_c6.hex_d6.Thm_OAI_Laughlin_Certificate_source_gram_18_15_15_s50
import Theorems.hex_1d.hex_77.Thm_OAI_Laughlin_Certificate_source_gram_18_15_17_s50
import Theorems.hex_bf.hex_0c.Thm_OAI_Laughlin_Certificate_source_gram_18_15_1_s50
import Theorems.hex_25.hex_0a.Thm_OAI_Laughlin_Certificate_source_gram_18_15_3_s50
import Theorems.hex_aa.hex_e0.Thm_OAI_Laughlin_Certificate_source_gram_18_15_5_s50
import Theorems.hex_c2.hex_19.Thm_OAI_Laughlin_Certificate_source_gram_18_15_7_s50
import Theorems.hex_c3.hex_1a.Thm_OAI_Laughlin_Certificate_source_gram_18_15_9_s50
import Theorems.hex_0b.hex_a6.Thm_OAI_Laughlin_Certificate_source_gram_18_17_11_s50
import Theorems.hex_25.hex_e2.Thm_OAI_Laughlin_Certificate_source_gram_18_17_13_s50
import Theorems.hex_9a.hex_dc.Thm_OAI_Laughlin_Certificate_source_gram_18_17_15_s50
import Theorems.hex_c9.hex_a1.Thm_OAI_Laughlin_Certificate_source_gram_18_17_17_s50
import Theorems.hex_be.hex_53.Thm_OAI_Laughlin_Certificate_source_gram_18_17_1_s50
import Theorems.hex_7b.hex_35.Thm_OAI_Laughlin_Certificate_source_gram_18_17_3_s50
import Theorems.hex_a8.hex_b0.Thm_OAI_Laughlin_Certificate_source_gram_18_17_5_s50
import Theorems.hex_b1.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_18_17_7_s50
import Theorems.hex_7b.hex_a1.Thm_OAI_Laughlin_Certificate_source_gram_18_17_9_s50
import Theorems.hex_e7.hex_49.Thm_OAI_Laughlin_Certificate_source_gram_18_3_17_s50
import Theorems.hex_af.hex_f0.Thm_OAI_Laughlin_Certificate_source_gram_18_3_1_s50
import Theorems.hex_66.hex_a2.Thm_OAI_Laughlin_Certificate_source_gram_18_5_11_s50
import Theorems.hex_4f.hex_09.Thm_OAI_Laughlin_Certificate_source_gram_18_5_13_s50
import Theorems.hex_f8.hex_32.Thm_OAI_Laughlin_Certificate_source_gram_18_5_15_s50
import Theorems.hex_09.hex_fe.Thm_OAI_Laughlin_Certificate_source_gram_18_5_17_s50
import Theorems.hex_fb.hex_d7.Thm_OAI_Laughlin_Certificate_source_gram_18_5_1_s50
import Theorems.hex_d0.hex_88.Thm_OAI_Laughlin_Certificate_source_gram_18_5_3_s50
import Theorems.hex_65.hex_11.Thm_OAI_Laughlin_Certificate_source_gram_18_5_5_s50
import Theorems.hex_03.hex_be.Thm_OAI_Laughlin_Certificate_source_gram_18_5_7_s50
import Theorems.hex_6d.hex_a6.Thm_OAI_Laughlin_Certificate_source_gram_18_5_9_s50
import Theorems.hex_3a.hex_6d.Thm_OAI_Laughlin_Certificate_source_gram_18_7_11_s50
import Theorems.hex_df.hex_65.Thm_OAI_Laughlin_Certificate_source_gram_18_7_13_s50
import Theorems.hex_a4.hex_f2.Thm_OAI_Laughlin_Certificate_source_gram_18_7_15_s50
import Theorems.hex_e4.hex_d0.Thm_OAI_Laughlin_Certificate_source_gram_18_7_17_s50
import Theorems.hex_d4.hex_9d.Thm_OAI_Laughlin_Certificate_source_gram_18_7_1_s50
import Theorems.hex_c5.hex_6a.Thm_OAI_Laughlin_Certificate_source_gram_18_7_3_s50
import Theorems.hex_26.hex_e6.Thm_OAI_Laughlin_Certificate_source_gram_18_7_5_s50
import Theorems.hex_c3.hex_2b.Thm_OAI_Laughlin_Certificate_source_gram_18_7_7_s50
import Theorems.hex_20.hex_50.Thm_OAI_Laughlin_Certificate_source_gram_18_7_9_s50
import Theorems.hex_ab.hex_2d.Thm_OAI_Laughlin_Certificate_source_gram_18_9_11_s50
import Theorems.hex_cd.hex_50.Thm_OAI_Laughlin_Certificate_source_gram_18_9_13_s50
import Theorems.hex_11.hex_65.Thm_OAI_Laughlin_Certificate_source_gram_18_9_15_s50
import Theorems.hex_35.hex_75.Thm_OAI_Laughlin_Certificate_source_gram_18_9_17_s50
import Theorems.hex_1a.hex_a9.Thm_OAI_Laughlin_Certificate_source_gram_18_9_1_s50
import Theorems.hex_a5.hex_8b.Thm_OAI_Laughlin_Certificate_source_gram_18_9_3_s50
import Theorems.hex_e9.hex_95.Thm_OAI_Laughlin_Certificate_source_gram_18_9_5_s50
import Theorems.hex_a1.hex_f9.Thm_OAI_Laughlin_Certificate_source_gram_18_9_7_s50
import Theorems.hex_87.hex_cc.Thm_OAI_Laughlin_Certificate_source_gram_18_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeQuadruples18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeQuadruples_18 : GramCompute.quadruples 18 = [(0,1,2,16), (0,1,3,15), (0,1,4,14), (0,1,5,13), (0,1,6,12), (0,1,7,11), (0,1,8,10), (0,2,3,14), (0,2,4,13), (0,2,5,12), (0,2,6,11), (0,2,7,10), (0,2,8,9), (0,3,4,12), (0,3,5,11), (0,3,6,10), (0,3,7,9), (0,4,5,10), (0,4,6,9), (0,4,7,8), (0,5,6,8), (1,2,3,13), (1,2,4,12), (1,2,5,11), (1,2,6,10), (1,2,7,9), (1,3,4,11), (1,3,5,10), (1,3,6,9), (1,3,7,8), (1,4,5,9), (1,4,6,8), (1,5,6,7), (2,3,4,10), (2,3,5,9), (2,3,6,8), (2,4,5,8), (2,4,6,7), (3,4,5,7)] := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram01Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_18_1_1 : GramCompute.ZFast 18 1 1 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_3 : GramCompute.ZFast 18 1 3 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_5 : GramCompute.ZFast 18 1 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_7 : GramCompute.ZFast 18 1 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_9 : GramCompute.ZFast 18 1 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_11 : GramCompute.ZFast 18 1 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_13 : GramCompute.ZFast 18 1 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_15 : GramCompute.ZFast 18 1 15 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_1_17 : GramCompute.ZFast 18 1 17 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram03Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_18_3_3 : GramCompute.ZFast 18 3 3 = (7846046208000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_5 : GramCompute.ZFast 18 3 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_7 : GramCompute.ZFast 18 3 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_9 : GramCompute.ZFast 18 3 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_11 : GramCompute.ZFast 18 3 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_13 : GramCompute.ZFast 18 3 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

theorem computeGram_18_3_15 : GramCompute.ZFast 18 3 15 = (-858161304000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_18]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem L_eq_fast (D r : ℕ) (A : ℕ × ℕ × ℕ × ℕ) : L D r A = LFast D r A := by
  simp only [L, LFast, V_eq_fast]

theorem Z_eq_fast (D r s : ℕ) : Z D r s = ZFast D r s := by
  simp only [Z, ZFast, L_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_NumericBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_eq_gramCompute (D r s : ℕ) : Z D r s = GramCompute.ZFast D r s := by
  exact Z_eq_fast D r s

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_18_1_1 : Z 18 1 1 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_1

theorem source_gram_18_1_3 : Z 18 1 3 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_3

theorem source_gram_18_1_5 : Z 18 1 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_5

theorem source_gram_18_1_7 : Z 18 1 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_7

theorem source_gram_18_1_9 : Z 18 1 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_9

theorem source_gram_18_1_11 : Z 18 1 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_11

theorem source_gram_18_1_13 : Z 18 1 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_13

theorem source_gram_18_1_15 : Z 18 1 15 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_15

theorem source_gram_18_1_17 : Z 18 1 17 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_1_17

theorem source_gram_18_3_3 : Z 18 3 3 = (7846046208000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_3

theorem source_gram_18_3_5 : Z 18 3 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_5

theorem source_gram_18_3_7 : Z 18 3 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_7

theorem source_gram_18_3_9 : Z 18 3 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_9

theorem source_gram_18_3_11 : Z 18 3 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_11

theorem source_gram_18_3_13 : Z 18 3 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_13

theorem source_gram_18_3_15 : Z 18 3 15 = (-858161304000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_18_3_15

theorem gram_18_s50_oai : gramRational 18 = candidateZ_18 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_gram_18_1_1
  · exact source_gram_18_1_3
  · exact source_gram_18_1_5
  · exact source_gram_18_1_7
  · exact source_gram_18_1_9
  · exact source_gram_18_1_11
  · exact source_gram_18_1_13
  · exact source_gram_18_1_15
  · exact source_gram_18_1_17
  · exact source_gram_18_3_1_s50
  · exact source_gram_18_3_3
  · exact source_gram_18_3_5
  · exact source_gram_18_3_7
  · exact source_gram_18_3_9
  · exact source_gram_18_3_11
  · exact source_gram_18_3_13
  · exact source_gram_18_3_15
  · exact source_gram_18_3_17_s50
  · exact source_gram_18_5_1_s50
  · exact source_gram_18_5_3_s50
  · exact source_gram_18_5_5_s50
  · exact source_gram_18_5_7_s50
  · exact source_gram_18_5_9_s50
  · exact source_gram_18_5_11_s50
  · exact source_gram_18_5_13_s50
  · exact source_gram_18_5_15_s50
  · exact source_gram_18_5_17_s50
  · exact source_gram_18_7_1_s50
  · exact source_gram_18_7_3_s50
  · exact source_gram_18_7_5_s50
  · exact source_gram_18_7_7_s50
  · exact source_gram_18_7_9_s50
  · exact source_gram_18_7_11_s50
  · exact source_gram_18_7_13_s50
  · exact source_gram_18_7_15_s50
  · exact source_gram_18_7_17_s50
  · exact source_gram_18_9_1_s50
  · exact source_gram_18_9_3_s50
  · exact source_gram_18_9_5_s50
  · exact source_gram_18_9_7_s50
  · exact source_gram_18_9_9_s50
  · exact source_gram_18_9_11_s50
  · exact source_gram_18_9_13_s50
  · exact source_gram_18_9_15_s50
  · exact source_gram_18_9_17_s50
  · exact source_gram_18_11_1_s50
  · exact source_gram_18_11_3_s50
  · exact source_gram_18_11_5_s50
  · exact source_gram_18_11_7_s50
  · exact source_gram_18_11_9_s50
  · exact source_gram_18_11_11_s50
  · exact source_gram_18_11_13_s50
  · exact source_gram_18_11_15_s50
  · exact source_gram_18_11_17_s50
  · exact source_gram_18_13_1_s50
  · exact source_gram_18_13_3_s50
  · exact source_gram_18_13_5_s50
  · exact source_gram_18_13_7_s50
  · exact source_gram_18_13_9_s50
  · exact source_gram_18_13_11_s50
  · exact source_gram_18_13_13_s50
  · exact source_gram_18_13_15_s50
  · exact source_gram_18_13_17_s50
  · exact source_gram_18_15_1_s50
  · exact source_gram_18_15_3_s50
  · exact source_gram_18_15_5_s50
  · exact source_gram_18_15_7_s50
  · exact source_gram_18_15_9_s50
  · exact source_gram_18_15_11_s50
  · exact source_gram_18_15_13_s50
  · exact source_gram_18_15_15_s50
  · exact source_gram_18_15_17_s50
  · exact source_gram_18_17_1_s50
  · exact source_gram_18_17_3_s50
  · exact source_gram_18_17_5_s50
  · exact source_gram_18_17_7_s50
  · exact source_gram_18_17_9_s50
  · exact source_gram_18_17_11_s50
  · exact source_gram_18_17_13_s50
  · exact source_gram_18_17_15_s50
  · exact source_gram_18_17_17_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.gram_18_s50_oai := @OAI.Laughlin.Certificate.gram_18_s50_oai
