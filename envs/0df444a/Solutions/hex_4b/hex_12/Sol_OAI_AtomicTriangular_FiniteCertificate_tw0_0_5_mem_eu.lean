-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:55:26.258227+00:00
-- url     : https://prove2.me/submissions/920be8d5-0d9c-4a7c-9957-fef3f7861ead

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_d2.hex_77.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_0_calc_eu
import Theorems.hex_44.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_10_calc_eu
import Theorems.hex_07.hex_62.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_11_calc_eu
import Theorems.hex_91.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_12_calc_eu
import Theorems.hex_39.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_15_calc_eu
import Theorems.hex_7a.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_16_calc_eu
import Theorems.hex_86.hex_27.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_17_calc_eu
import Theorems.hex_c0.hex_3b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_1_calc_eu
import Theorems.hex_6c.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_2_calc_eu
import Theorems.hex_10.hex_ee.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_3_calc_eu
import Theorems.hex_e8.hex_d1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_4_calc_eu
import Theorems.hex_73.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_5_calc_eu
import Theorems.hex_ce.hex_a1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_6_calc_eu
import Theorems.hex_24.hex_13.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_7_calc_eu
import Theorems.hex_fe.hex_01.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_8_calc_eu
import Theorems.hex_ec.hex_99.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave005
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_5_13_calc (j : Fin 31) : taylorWaveBox 0 0 5 13 j = tw0_0_5_13 j := by
  revert j
  decide +kernel
lemma tw0_0_5_14_calc (j : Fin 31) : taylorWaveBox 0 0 5 14 j = tw0_0_5_14 j := by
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
lemma tw0_0_5_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw0_0_5 l j).Mem (taylorWave 0 0 (nearNode 5) l.val (frequency j)) := by
  have he : taylorWaveBox 0 0 5 l j = tw0_0_5 l j := by
    fin_cases l
    · exact tw0_0_5_0_calc_eu j
    · exact tw0_0_5_1_calc_eu j
    · exact tw0_0_5_2_calc_eu j
    · exact tw0_0_5_3_calc_eu j
    · exact tw0_0_5_4_calc_eu j
    · exact tw0_0_5_5_calc_eu j
    · exact tw0_0_5_6_calc_eu j
    · exact tw0_0_5_7_calc_eu j
    · exact tw0_0_5_8_calc_eu j
    · exact tw0_0_5_9_calc_eu j
    · exact tw0_0_5_10_calc_eu j
    · exact tw0_0_5_11_calc_eu j
    · exact tw0_0_5_12_calc_eu j
    · exact tw0_0_5_13_calc j
    · exact tw0_0_5_14_calc j
    · exact tw0_0_5_15_calc_eu j
    · exact tw0_0_5_16_calc_eu j
    · exact tw0_0_5_17_calc_eu j
    · exact tw0_0_5_18_calc j
    · exact tw0_0_5_19_calc j
    · exact tw0_0_5_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 0 0 5 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_eu_oai
