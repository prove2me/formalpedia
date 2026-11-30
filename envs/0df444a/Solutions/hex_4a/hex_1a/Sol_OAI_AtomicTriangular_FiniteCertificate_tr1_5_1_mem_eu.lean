-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_5_1_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:52:17.652345+00:00
-- url     : https://prove2.me/submissions/d0a10556-797e-4956-88f3-5b6b249a4f0d

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_a8.hex_f2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_0_calc_eu
import Theorems.hex_a8.hex_2a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_10_calc_eu
import Theorems.hex_42.hex_aa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_11_calc_eu
import Theorems.hex_94.hex_92.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_12_calc_eu
import Theorems.hex_9c.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_13_calc_eu
import Theorems.hex_8b.hex_91.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_14_calc_eu
import Theorems.hex_b0.hex_0b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_15_calc_eu
import Theorems.hex_c5.hex_08.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_16_calc_eu
import Theorems.hex_a3.hex_b1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_17_calc_eu
import Theorems.hex_33.hex_2b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_18_calc_eu
import Theorems.hex_5c.hex_63.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_1_calc_eu
import Theorems.hex_7d.hex_f3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_2_calc_eu
import Theorems.hex_33.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_3_calc_eu
import Theorems.hex_54.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_4_calc_eu
import Theorems.hex_cb.hex_91.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_5_calc_eu
import Theorems.hex_b0.hex_7f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_6_calc_eu
import Theorems.hex_6e.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_7_calc_eu
import Theorems.hex_34.hex_34.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_8_calc_eu
import Theorems.hex_2b.hex_53.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_1_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_5_1_19_calc (r : Fin 8) : taylorRowBox 1 5 1 19 r = tr1_5_1_19 r := by
  revert r
  decide +kernel
lemma tr1_5_1_20_calc (r : Fin 8) : taylorRowBox 1 5 1 20 r = tr1_5_1_20 r := by
  revert r
  decide +kernel
lemma tr1_5_1_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr1_5_1 l r).Mem (taylorRow 1 (nearNode 5) (nearDisplacement 5 1) l.val r) := by
  have he : taylorRowBox 1 5 1 l r = tr1_5_1 l r := by
    fin_cases l
    · exact tr1_5_1_0_calc_eu r
    · exact tr1_5_1_1_calc_eu r
    · exact tr1_5_1_2_calc_eu r
    · exact tr1_5_1_3_calc_eu r
    · exact tr1_5_1_4_calc_eu r
    · exact tr1_5_1_5_calc_eu r
    · exact tr1_5_1_6_calc_eu r
    · exact tr1_5_1_7_calc_eu r
    · exact tr1_5_1_8_calc_eu r
    · exact tr1_5_1_9_calc_eu r
    · exact tr1_5_1_10_calc_eu r
    · exact tr1_5_1_11_calc_eu r
    · exact tr1_5_1_12_calc_eu r
    · exact tr1_5_1_13_calc_eu r
    · exact tr1_5_1_14_calc_eu r
    · exact tr1_5_1_15_calc_eu r
    · exact tr1_5_1_16_calc_eu r
    · exact tr1_5_1_17_calc_eu r
    · exact tr1_5_1_18_calc_eu r
    · exact tr1_5_1_19_calc r
    · exact tr1_5_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 1 5 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_5_1_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_5_1_mem_eu_oai
