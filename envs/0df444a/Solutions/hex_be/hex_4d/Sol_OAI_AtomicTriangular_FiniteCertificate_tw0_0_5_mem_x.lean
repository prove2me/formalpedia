-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:27:07.888116+00:00
-- url     : https://prove2.me/submissions/0bf4438d-baa0-4779-9fd1-3ecaf373ffea

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_ea.hex_87.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_0_calc_x
import Theorems.hex_96.hex_0e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_10_calc_x
import Theorems.hex_4a.hex_3d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_11_calc_x
import Theorems.hex_d1.hex_76.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_12_calc_x
import Theorems.hex_20.hex_c0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_13_calc_x
import Theorems.hex_83.hex_b1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_15_calc_x
import Theorems.hex_33.hex_71.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_1_calc_x
import Theorems.hex_f1.hex_97.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_2_calc_x
import Theorems.hex_18.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_3_calc_x
import Theorems.hex_1b.hex_68.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_4_calc_x
import Theorems.hex_09.hex_8d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_5_calc_x
import Theorems.hex_69.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_6_calc_x
import Theorems.hex_2b.hex_3c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_7_calc_x
import Theorems.hex_cc.hex_89.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_8_calc_x
import Theorems.hex_9a.hex_53.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave005
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_5_14_calc (j : Fin 31) : taylorWaveBox 0 0 5 14 j = tw0_0_5_14 j := by
  revert j
  decide +kernel
lemma tw0_0_5_16_calc (j : Fin 31) : taylorWaveBox 0 0 5 16 j = tw0_0_5_16 j := by
  revert j
  decide +kernel
lemma tw0_0_5_17_calc (j : Fin 31) : taylorWaveBox 0 0 5 17 j = tw0_0_5_17 j := by
  revert j
  decide +kernel
lemma tw0_0_5_18_calc (j : Fin 31) : taylorWaveBox 0 0 5 18 j = tw0_0_5_18 j := by
  revert j
  decide +kernel
lemma tw0_0_5_19_calc (j : Fin 31) : taylorWaveBox 0 0 5 19 j = tw0_0_5_19 j := by
  revert j
  decide +kernel
lemma tw0_0_5_20_calc (j : Fin 31) : taylorWaveBox 0 0 5 20 j = tw0_0_5_20 j := by
  revert j
  decide +kernel
lemma tw0_0_5_mem_x_oai (l : Fin 21) (j : Fin 31) : (tw0_0_5 l j).Mem (taylorWave 0 0 (nearNode 5) l.val (frequency j)) := by
  have he : taylorWaveBox 0 0 5 l j = tw0_0_5 l j := by
    fin_cases l
    · exact tw0_0_5_0_calc_x j
    · exact tw0_0_5_1_calc_x j
    · exact tw0_0_5_2_calc_x j
    · exact tw0_0_5_3_calc_x j
    · exact tw0_0_5_4_calc_x j
    · exact tw0_0_5_5_calc_x j
    · exact tw0_0_5_6_calc_x j
    · exact tw0_0_5_7_calc_x j
    · exact tw0_0_5_8_calc_x j
    · exact tw0_0_5_9_calc_x j
    · exact tw0_0_5_10_calc_x j
    · exact tw0_0_5_11_calc_x j
    · exact tw0_0_5_12_calc_x j
    · exact tw0_0_5_13_calc_x j
    · exact tw0_0_5_14_calc j
    · exact tw0_0_5_15_calc_x j
    · exact tw0_0_5_16_calc j
    · exact tw0_0_5_17_calc j
    · exact tw0_0_5_18_calc j
    · exact tw0_0_5_19_calc j
    · exact tw0_0_5_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 0 0 5 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_x_oai
