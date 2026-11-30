-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_4_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:01:29.392557+00:00
-- url     : https://prove2.me/submissions/213d1bec-1a49-4c27-b698-8e0742177387

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_05.hex_9c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_0_calc_x
import Theorems.hex_4c.hex_8a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_10_calc_x
import Theorems.hex_10.hex_fb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_11_calc_x
import Theorems.hex_23.hex_23.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_12_calc_x
import Theorems.hex_51.hex_7e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_13_calc_x
import Theorems.hex_b5.hex_c9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_14_calc_x
import Theorems.hex_43.hex_65.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_15_calc_x
import Theorems.hex_2e.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_16_calc_x
import Theorems.hex_42.hex_79.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_17_calc_x
import Theorems.hex_a3.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_18_calc_x
import Theorems.hex_55.hex_88.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_1_calc_x
import Theorems.hex_dc.hex_ff.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_2_calc_x
import Theorems.hex_9d.hex_69.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_3_calc_x
import Theorems.hex_c1.hex_b8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_4_calc_x
import Theorems.hex_30.hex_23.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_5_calc_x
import Theorems.hex_57.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_6_calc_x
import Theorems.hex_89.hex_ef.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_7_calc_x
import Theorems.hex_4b.hex_0f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_8_calc_x
import Theorems.hex_24.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_4_1_19_calc (r : Fin 8) : taylorRowBox 1 4 1 19 r = tr1_4_1_19 r := by
  revert r
  decide +kernel
lemma tr1_4_1_20_calc (r : Fin 8) : taylorRowBox 1 4 1 20 r = tr1_4_1_20 r := by
  revert r
  decide +kernel
lemma tr1_4_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_4_1 l r).Mem (taylorRow 1 (nearNode 4) (nearDisplacement 4 1) l.val r) := by
  have he : taylorRowBox 1 4 1 l r = tr1_4_1 l r := by
    fin_cases l
    · exact tr1_4_1_0_calc_x r
    · exact tr1_4_1_1_calc_x r
    · exact tr1_4_1_2_calc_x r
    · exact tr1_4_1_3_calc_x r
    · exact tr1_4_1_4_calc_x r
    · exact tr1_4_1_5_calc_x r
    · exact tr1_4_1_6_calc_x r
    · exact tr1_4_1_7_calc_x r
    · exact tr1_4_1_8_calc_x r
    · exact tr1_4_1_9_calc_x r
    · exact tr1_4_1_10_calc_x r
    · exact tr1_4_1_11_calc_x r
    · exact tr1_4_1_12_calc_x r
    · exact tr1_4_1_13_calc_x r
    · exact tr1_4_1_14_calc_x r
    · exact tr1_4_1_15_calc_x r
    · exact tr1_4_1_16_calc_x r
    · exact tr1_4_1_17_calc_x r
    · exact tr1_4_1_18_calc_x r
    · exact tr1_4_1_19_calc r
    · exact tr1_4_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 1 4 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_4_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_4_1_mem_x_oai
