-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_5_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:09:33.391094+00:00
-- url     : https://prove2.me/submissions/67923203-886d-4e9d-8c70-4b2be09103dd

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_54.hex_87.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_0_calc_eu
import Theorems.hex_e6.hex_7b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_10_calc_eu
import Theorems.hex_40.hex_63.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_11_calc_eu
import Theorems.hex_8c.hex_46.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_12_calc_eu
import Theorems.hex_c2.hex_a4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_13_calc_eu
import Theorems.hex_ed.hex_7f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_14_calc_eu
import Theorems.hex_7a.hex_a5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_15_calc_eu
import Theorems.hex_9b.hex_1b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_16_calc_eu
import Theorems.hex_2b.hex_ce.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_17_calc_eu
import Theorems.hex_dd.hex_d9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_18_calc_eu
import Theorems.hex_b0.hex_01.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_1_calc_eu
import Theorems.hex_9b.hex_e5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_2_calc_eu
import Theorems.hex_d1.hex_8a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_3_calc_eu
import Theorems.hex_09.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_4_calc_eu
import Theorems.hex_c7.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_5_calc_eu
import Theorems.hex_f9.hex_96.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_6_calc_eu
import Theorems.hex_2c.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_7_calc_eu
import Theorems.hex_d6.hex_9d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_8_calc_eu
import Theorems.hex_0c.hex_03.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows05
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_5_0_19_calc (r : Fin 8) : taylorRowBox 0 5 0 19 r = tr0_5_0_19 r := by
  revert r
  decide +kernel
lemma tr0_5_0_20_calc (r : Fin 8) : taylorRowBox 0 5 0 20 r = tr0_5_0_20 r := by
  revert r
  decide +kernel
lemma tr0_5_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_5_0 l r).Mem (taylorRow 0 (nearNode 5) (nearDisplacement 5 0) l.val r) := by
  have he : taylorRowBox 0 5 0 l r = tr0_5_0 l r := by
    fin_cases l
    · exact tr0_5_0_0_calc_eu r
    · exact tr0_5_0_1_calc_eu r
    · exact tr0_5_0_2_calc_eu r
    · exact tr0_5_0_3_calc_eu r
    · exact tr0_5_0_4_calc_eu r
    · exact tr0_5_0_5_calc_eu r
    · exact tr0_5_0_6_calc_eu r
    · exact tr0_5_0_7_calc_eu r
    · exact tr0_5_0_8_calc_eu r
    · exact tr0_5_0_9_calc_eu r
    · exact tr0_5_0_10_calc_eu r
    · exact tr0_5_0_11_calc_eu r
    · exact tr0_5_0_12_calc_eu r
    · exact tr0_5_0_13_calc_eu r
    · exact tr0_5_0_14_calc_eu r
    · exact tr0_5_0_15_calc_eu r
    · exact tr0_5_0_16_calc_eu r
    · exact tr0_5_0_17_calc_eu r
    · exact tr0_5_0_18_calc_eu r
    · exact tr0_5_0_19_calc r
    · exact tr0_5_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 5 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_5_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_5_0_mem_eu_oai
