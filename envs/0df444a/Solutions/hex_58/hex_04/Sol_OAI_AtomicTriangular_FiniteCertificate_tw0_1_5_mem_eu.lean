-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_1_5_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T22:02:12.148047+00:00
-- url     : https://prove2.me/submissions/e72600f3-ab7d-4a2e-97c2-b11f7560e2b9

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_df.hex_25.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_0_calc_eu
import Theorems.hex_f2.hex_fd.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_10_calc_eu
import Theorems.hex_81.hex_c3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_11_calc_eu
import Theorems.hex_2b.hex_a6.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_12_calc_eu
import Theorems.hex_0d.hex_d8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_13_calc_eu
import Theorems.hex_cb.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_14_calc_eu
import Theorems.hex_8a.hex_f9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_15_calc_eu
import Theorems.hex_8c.hex_fc.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_1_calc_eu
import Theorems.hex_36.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_2_calc_eu
import Theorems.hex_95.hex_07.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_3_calc_eu
import Theorems.hex_51.hex_21.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_4_calc_eu
import Theorems.hex_c9.hex_88.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_5_calc_eu
import Theorems.hex_c7.hex_0f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_6_calc_eu
import Theorems.hex_97.hex_0a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_7_calc_eu
import Theorems.hex_41.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_8_calc_eu
import Theorems.hex_a2.hex_39.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_5_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave015
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_1_5_16_calc (j : Fin 31) : taylorWaveBox 0 1 5 16 j = tw0_1_5_16 j := by
  revert j
  decide +kernel
lemma tw0_1_5_17_calc (j : Fin 31) : taylorWaveBox 0 1 5 17 j = tw0_1_5_17 j := by
  revert j
  decide +kernel
lemma tw0_1_5_18_calc (j : Fin 31) : taylorWaveBox 0 1 5 18 j = tw0_1_5_18 j := by
  revert j
  decide +kernel
lemma tw0_1_5_19_calc (j : Fin 31) : taylorWaveBox 0 1 5 19 j = tw0_1_5_19 j := by
  revert j
  decide +kernel
lemma tw0_1_5_20_calc (j : Fin 31) : taylorWaveBox 0 1 5 20 j = tw0_1_5_20 j := by
  revert j
  decide +kernel
lemma tw0_1_5_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw0_1_5 l j).Mem (taylorWave 0 1 (nearNode 5) l.val (frequency j)) := by
  have he : taylorWaveBox 0 1 5 l j = tw0_1_5 l j := by
    fin_cases l
    · exact tw0_1_5_0_calc_eu j
    · exact tw0_1_5_1_calc_eu j
    · exact tw0_1_5_2_calc_eu j
    · exact tw0_1_5_3_calc_eu j
    · exact tw0_1_5_4_calc_eu j
    · exact tw0_1_5_5_calc_eu j
    · exact tw0_1_5_6_calc_eu j
    · exact tw0_1_5_7_calc_eu j
    · exact tw0_1_5_8_calc_eu j
    · exact tw0_1_5_9_calc_eu j
    · exact tw0_1_5_10_calc_eu j
    · exact tw0_1_5_11_calc_eu j
    · exact tw0_1_5_12_calc_eu j
    · exact tw0_1_5_13_calc_eu j
    · exact tw0_1_5_14_calc_eu j
    · exact tw0_1_5_15_calc_eu j
    · exact tw0_1_5_16_calc j
    · exact tw0_1_5_17_calc j
    · exact tw0_1_5_18_calc j
    · exact tw0_1_5_19_calc j
    · exact tw0_1_5_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 0 1 5 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_1_5_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_1_5_mem_eu_oai
