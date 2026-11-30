-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_2_1_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:50:15.877608+00:00
-- url     : https://prove2.me/submissions/9bd9bb41-9404-42a4-a32f-a5646fa2512c

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_fb.hex_a9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_0_calc_eu
import Theorems.hex_2e.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_10_calc_eu
import Theorems.hex_d4.hex_a4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_11_calc_eu
import Theorems.hex_b8.hex_00.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_12_calc_eu
import Theorems.hex_4f.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_13_calc_eu
import Theorems.hex_b4.hex_15.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_14_calc_eu
import Theorems.hex_f4.hex_9b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_15_calc_eu
import Theorems.hex_f7.hex_5e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_16_calc_eu
import Theorems.hex_7c.hex_f6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_17_calc_eu
import Theorems.hex_9f.hex_d8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_18_calc_eu
import Theorems.hex_d1.hex_0c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_19_calc_eu
import Theorems.hex_eb.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_1_calc_eu
import Theorems.hex_92.hex_3d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_20_calc_eu
import Theorems.hex_b1.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_2_calc_eu
import Theorems.hex_5e.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_3_calc_eu
import Theorems.hex_ac.hex_fb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_4_calc_eu
import Theorems.hex_aa.hex_42.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_5_calc_eu
import Theorems.hex_b0.hex_c8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_6_calc_eu
import Theorems.hex_67.hex_36.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_2_1_7_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_2_1_8_calc (r : Fin 8) : taylorRowBox 1 2 1 8 r = tr1_2_1_8 r := by
  revert r
  decide +kernel
lemma tr1_2_1_9_calc (r : Fin 8) : taylorRowBox 1 2 1 9 r = tr1_2_1_9 r := by
  revert r
  decide +kernel
lemma tr1_2_1_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr1_2_1 l r).Mem (taylorRow 1 (nearNode 2) (nearDisplacement 2 1) l.val r) := by
  have he : taylorRowBox 1 2 1 l r = tr1_2_1 l r := by
    fin_cases l
    · exact tr1_2_1_0_calc_eu r
    · exact tr1_2_1_1_calc_eu r
    · exact tr1_2_1_2_calc_eu r
    · exact tr1_2_1_3_calc_eu r
    · exact tr1_2_1_4_calc_eu r
    · exact tr1_2_1_5_calc_eu r
    · exact tr1_2_1_6_calc_eu r
    · exact tr1_2_1_7_calc_eu r
    · exact tr1_2_1_8_calc r
    · exact tr1_2_1_9_calc r
    · exact tr1_2_1_10_calc_eu r
    · exact tr1_2_1_11_calc_eu r
    · exact tr1_2_1_12_calc_eu r
    · exact tr1_2_1_13_calc_eu r
    · exact tr1_2_1_14_calc_eu r
    · exact tr1_2_1_15_calc_eu r
    · exact tr1_2_1_16_calc_eu r
    · exact tr1_2_1_17_calc_eu r
    · exact tr1_2_1_18_calc_eu r
    · exact tr1_2_1_19_calc_eu r
    · exact tr1_2_1_20_calc_eu r
  rw [← he]
  exact taylorRowBox_mem_eu 1 2 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_2_1_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_2_1_mem_eu_oai
