-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_3_1_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:08:04.939977+00:00
-- url     : https://prove2.me/submissions/0e6b1444-6eef-4622-8ed4-9efc69eecb78

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_a7.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_0_calc_eu
import Theorems.hex_9f.hex_0a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_10_calc_eu
import Theorems.hex_70.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_11_calc_eu
import Theorems.hex_ad.hex_07.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_12_calc_eu
import Theorems.hex_aa.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_13_calc_eu
import Theorems.hex_ea.hex_81.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_14_calc_eu
import Theorems.hex_3d.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_15_calc_eu
import Theorems.hex_e6.hex_ec.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_16_calc_eu
import Theorems.hex_50.hex_73.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_17_calc_eu
import Theorems.hex_03.hex_e4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_1_calc_eu
import Theorems.hex_c3.hex_74.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_2_calc_eu
import Theorems.hex_41.hex_e7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_3_calc_eu
import Theorems.hex_d7.hex_e0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_4_calc_eu
import Theorems.hex_31.hex_d9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_5_calc_eu
import Theorems.hex_80.hex_79.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_6_calc_eu
import Theorems.hex_b9.hex_d7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_7_calc_eu
import Theorems.hex_7d.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_8_calc_eu
import Theorems.hex_c6.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_1_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows03
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_3_1_18_calc (r : Fin 8) : taylorRowBox 0 3 1 18 r = tr0_3_1_18 r := by
  revert r
  decide +kernel
lemma tr0_3_1_19_calc (r : Fin 8) : taylorRowBox 0 3 1 19 r = tr0_3_1_19 r := by
  revert r
  decide +kernel
lemma tr0_3_1_20_calc (r : Fin 8) : taylorRowBox 0 3 1 20 r = tr0_3_1_20 r := by
  revert r
  decide +kernel
lemma tr0_3_1_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_3_1 l r).Mem (taylorRow 0 (nearNode 3) (nearDisplacement 3 1) l.val r) := by
  have he : taylorRowBox 0 3 1 l r = tr0_3_1 l r := by
    fin_cases l
    · exact tr0_3_1_0_calc_eu r
    · exact tr0_3_1_1_calc_eu r
    · exact tr0_3_1_2_calc_eu r
    · exact tr0_3_1_3_calc_eu r
    · exact tr0_3_1_4_calc_eu r
    · exact tr0_3_1_5_calc_eu r
    · exact tr0_3_1_6_calc_eu r
    · exact tr0_3_1_7_calc_eu r
    · exact tr0_3_1_8_calc_eu r
    · exact tr0_3_1_9_calc_eu r
    · exact tr0_3_1_10_calc_eu r
    · exact tr0_3_1_11_calc_eu r
    · exact tr0_3_1_12_calc_eu r
    · exact tr0_3_1_13_calc_eu r
    · exact tr0_3_1_14_calc_eu r
    · exact tr0_3_1_15_calc_eu r
    · exact tr0_3_1_16_calc_eu r
    · exact tr0_3_1_17_calc_eu r
    · exact tr0_3_1_18_calc r
    · exact tr0_3_1_19_calc r
    · exact tr0_3_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 3 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_3_1_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_3_1_mem_eu_oai
