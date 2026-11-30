-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_6_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:28:38.222419+00:00
-- url     : https://prove2.me/submissions/d4140a15-4ad9-45b4-9ed3-e8367065aa73

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_07.hex_7d.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_0_calc_x
import Theorems.hex_e3.hex_28.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_10_calc_x
import Theorems.hex_aa.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_11_calc_x
import Theorems.hex_b1.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_12_calc_x
import Theorems.hex_15.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_13_calc_x
import Theorems.hex_c4.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_14_calc_x
import Theorems.hex_b1.hex_00.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_15_calc_x
import Theorems.hex_1e.hex_2b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_1_calc_x
import Theorems.hex_28.hex_4f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_2_calc_x
import Theorems.hex_87.hex_dd.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_3_calc_x
import Theorems.hex_a8.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_4_calc_x
import Theorems.hex_5d.hex_3b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_5_calc_x
import Theorems.hex_c0.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_6_calc_x
import Theorems.hex_f5.hex_96.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_7_calc_x
import Theorems.hex_cc.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_8_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave006
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_6_9_calc (j : Fin 31) : taylorWaveBox 0 0 6 9 j = tw0_0_6_9 j := by
  revert j
  decide +kernel
lemma tw0_0_6_16_calc (j : Fin 31) : taylorWaveBox 0 0 6 16 j = tw0_0_6_16 j := by
  revert j
  decide +kernel
lemma tw0_0_6_17_calc (j : Fin 31) : taylorWaveBox 0 0 6 17 j = tw0_0_6_17 j := by
  revert j
  decide +kernel
lemma tw0_0_6_18_calc (j : Fin 31) : taylorWaveBox 0 0 6 18 j = tw0_0_6_18 j := by
  revert j
  decide +kernel
lemma tw0_0_6_19_calc (j : Fin 31) : taylorWaveBox 0 0 6 19 j = tw0_0_6_19 j := by
  revert j
  decide +kernel
lemma tw0_0_6_20_calc (j : Fin 31) : taylorWaveBox 0 0 6 20 j = tw0_0_6_20 j := by
  revert j
  decide +kernel
lemma tw0_0_6_mem_x_oai (l : Fin 21) (j : Fin 31) : (tw0_0_6 l j).Mem (taylorWave 0 0 (nearNode 6) l.val (frequency j)) := by
  have he : taylorWaveBox 0 0 6 l j = tw0_0_6 l j := by
    fin_cases l
    · exact tw0_0_6_0_calc_x j
    · exact tw0_0_6_1_calc_x j
    · exact tw0_0_6_2_calc_x j
    · exact tw0_0_6_3_calc_x j
    · exact tw0_0_6_4_calc_x j
    · exact tw0_0_6_5_calc_x j
    · exact tw0_0_6_6_calc_x j
    · exact tw0_0_6_7_calc_x j
    · exact tw0_0_6_8_calc_x j
    · exact tw0_0_6_9_calc j
    · exact tw0_0_6_10_calc_x j
    · exact tw0_0_6_11_calc_x j
    · exact tw0_0_6_12_calc_x j
    · exact tw0_0_6_13_calc_x j
    · exact tw0_0_6_14_calc_x j
    · exact tw0_0_6_15_calc_x j
    · exact tw0_0_6_16_calc j
    · exact tw0_0_6_17_calc j
    · exact tw0_0_6_18_calc j
    · exact tw0_0_6_19_calc j
    · exact tw0_0_6_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 0 0 6 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_6_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_6_mem_x_oai
