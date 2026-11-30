-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_0_5_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:51:58.026206+00:00
-- url     : https://prove2.me/submissions/17608892-9990-4c7f-ab71-c74698a438b2

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_1b.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_0_calc_x
import Theorems.hex_00.hex_0a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_10_calc_x
import Theorems.hex_e0.hex_a2.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_11_calc_x
import Theorems.hex_07.hex_a8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_12_calc_x
import Theorems.hex_2e.hex_6e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_13_calc_x
import Theorems.hex_94.hex_bf.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_14_calc_x
import Theorems.hex_e6.hex_16.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_1_calc_x
import Theorems.hex_22.hex_e7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_2_calc_x
import Theorems.hex_76.hex_2f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_3_calc_x
import Theorems.hex_9e.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_4_calc_x
import Theorems.hex_ec.hex_1a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_5_calc_x
import Theorems.hex_0d.hex_8d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_6_calc_x
import Theorems.hex_8b.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_7_calc_x
import Theorems.hex_4c.hex_34.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_8_calc_x
import Theorems.hex_31.hex_4f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave105
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_5_15_calc (j : Fin 31) : taylorWaveBox 1 0 5 15 j = tw1_0_5_15 j := by
  revert j
  decide +kernel
lemma tw1_0_5_16_calc (j : Fin 31) : taylorWaveBox 1 0 5 16 j = tw1_0_5_16 j := by
  revert j
  decide +kernel
lemma tw1_0_5_17_calc (j : Fin 31) : taylorWaveBox 1 0 5 17 j = tw1_0_5_17 j := by
  revert j
  decide +kernel
lemma tw1_0_5_18_calc (j : Fin 31) : taylorWaveBox 1 0 5 18 j = tw1_0_5_18 j := by
  revert j
  decide +kernel
lemma tw1_0_5_19_calc (j : Fin 31) : taylorWaveBox 1 0 5 19 j = tw1_0_5_19 j := by
  revert j
  decide +kernel
lemma tw1_0_5_20_calc (j : Fin 31) : taylorWaveBox 1 0 5 20 j = tw1_0_5_20 j := by
  revert j
  decide +kernel
lemma tw1_0_5_mem_x_oai (l : Fin 21) (j : Fin 31) : (tw1_0_5 l j).Mem (taylorWave 1 0 (nearNode 5) l.val (frequency j)) := by
  have he : taylorWaveBox 1 0 5 l j = tw1_0_5 l j := by
    fin_cases l
    · exact tw1_0_5_0_calc_x j
    · exact tw1_0_5_1_calc_x j
    · exact tw1_0_5_2_calc_x j
    · exact tw1_0_5_3_calc_x j
    · exact tw1_0_5_4_calc_x j
    · exact tw1_0_5_5_calc_x j
    · exact tw1_0_5_6_calc_x j
    · exact tw1_0_5_7_calc_x j
    · exact tw1_0_5_8_calc_x j
    · exact tw1_0_5_9_calc_x j
    · exact tw1_0_5_10_calc_x j
    · exact tw1_0_5_11_calc_x j
    · exact tw1_0_5_12_calc_x j
    · exact tw1_0_5_13_calc_x j
    · exact tw1_0_5_14_calc_x j
    · exact tw1_0_5_15_calc j
    · exact tw1_0_5_16_calc j
    · exact tw1_0_5_17_calc j
    · exact tw1_0_5_18_calc j
    · exact tw1_0_5_19_calc j
    · exact tw1_0_5_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 1 0 5 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_0_5_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_0_5_mem_x_oai
