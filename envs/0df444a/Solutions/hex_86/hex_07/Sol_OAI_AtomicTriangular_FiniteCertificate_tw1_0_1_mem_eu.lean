-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T22:06:54.983445+00:00
-- url     : https://prove2.me/submissions/4387af90-3efa-4d76-8eb2-5aee333dcf6f

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_8a.hex_c8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_0_calc_eu
import Theorems.hex_9a.hex_e5.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_10_calc_eu
import Theorems.hex_3d.hex_e3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_12_calc_eu
import Theorems.hex_9c.hex_3f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_13_calc_eu
import Theorems.hex_bb.hex_47.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_14_calc_eu
import Theorems.hex_16.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_15_calc_eu
import Theorems.hex_da.hex_1e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_16_calc_eu
import Theorems.hex_be.hex_1d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_1_calc_eu
import Theorems.hex_31.hex_12.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_2_calc_eu
import Theorems.hex_7e.hex_3a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_3_calc_eu
import Theorems.hex_0f.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_4_calc_eu
import Theorems.hex_d6.hex_0b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_5_calc_eu
import Theorems.hex_d4.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_6_calc_eu
import Theorems.hex_fe.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_7_calc_eu
import Theorems.hex_98.hex_da.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_8_calc_eu
import Theorems.hex_f9.hex_a4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave101
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_1_11_calc (j : Fin 31) : taylorWaveBox 1 0 1 11 j = tw1_0_1_11 j := by
  revert j
  decide +kernel
lemma tw1_0_1_17_calc (j : Fin 31) : taylorWaveBox 1 0 1 17 j = tw1_0_1_17 j := by
  revert j
  decide +kernel
lemma tw1_0_1_18_calc (j : Fin 31) : taylorWaveBox 1 0 1 18 j = tw1_0_1_18 j := by
  revert j
  decide +kernel
lemma tw1_0_1_19_calc (j : Fin 31) : taylorWaveBox 1 0 1 19 j = tw1_0_1_19 j := by
  revert j
  decide +kernel
lemma tw1_0_1_20_calc (j : Fin 31) : taylorWaveBox 1 0 1 20 j = tw1_0_1_20 j := by
  revert j
  decide +kernel
lemma tw1_0_1_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_0_1 l j).Mem (taylorWave 1 0 (nearNode 1) l.val (frequency j)) := by
  have he : taylorWaveBox 1 0 1 l j = tw1_0_1 l j := by
    fin_cases l
    · exact tw1_0_1_0_calc_eu j
    · exact tw1_0_1_1_calc_eu j
    · exact tw1_0_1_2_calc_eu j
    · exact tw1_0_1_3_calc_eu j
    · exact tw1_0_1_4_calc_eu j
    · exact tw1_0_1_5_calc_eu j
    · exact tw1_0_1_6_calc_eu j
    · exact tw1_0_1_7_calc_eu j
    · exact tw1_0_1_8_calc_eu j
    · exact tw1_0_1_9_calc_eu j
    · exact tw1_0_1_10_calc_eu j
    · exact tw1_0_1_11_calc j
    · exact tw1_0_1_12_calc_eu j
    · exact tw1_0_1_13_calc_eu j
    · exact tw1_0_1_14_calc_eu j
    · exact tw1_0_1_15_calc_eu j
    · exact tw1_0_1_16_calc_eu j
    · exact tw1_0_1_17_calc j
    · exact tw1_0_1_18_calc j
    · exact tw1_0_1_19_calc j
    · exact tw1_0_1_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 0 1 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_mem_eu_oai
