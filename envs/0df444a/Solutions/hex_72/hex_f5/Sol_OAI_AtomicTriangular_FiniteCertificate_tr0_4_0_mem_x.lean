-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_4_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:14:31.221372+00:00
-- url     : https://prove2.me/submissions/5d164370-c7d3-435f-b1d1-92adaa4ae0f9

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_c3.hex_87.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_0_calc_x
import Theorems.hex_32.hex_e5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_10_calc_x
import Theorems.hex_4a.hex_e5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_11_calc_x
import Theorems.hex_e2.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_12_calc_x
import Theorems.hex_78.hex_b4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_13_calc_x
import Theorems.hex_a5.hex_bf.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_14_calc_x
import Theorems.hex_1b.hex_c4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_15_calc_x
import Theorems.hex_ad.hex_8d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_16_calc_x
import Theorems.hex_da.hex_1f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_17_calc_x
import Theorems.hex_67.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_18_calc_x
import Theorems.hex_1b.hex_97.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_1_calc_x
import Theorems.hex_65.hex_13.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_2_calc_x
import Theorems.hex_e9.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_3_calc_x
import Theorems.hex_9d.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_4_calc_x
import Theorems.hex_2e.hex_e2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_5_calc_x
import Theorems.hex_c1.hex_90.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_6_calc_x
import Theorems.hex_a4.hex_58.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_7_calc_x
import Theorems.hex_d3.hex_f1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_8_calc_x
import Theorems.hex_f5.hex_ee.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_4_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows04
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_4_0_19_calc (r : Fin 8) : taylorRowBox 0 4 0 19 r = tr0_4_0_19 r := by
  revert r
  decide +kernel
lemma tr0_4_0_20_calc (r : Fin 8) : taylorRowBox 0 4 0 20 r = tr0_4_0_20 r := by
  revert r
  decide +kernel
lemma tr0_4_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_4_0 l r).Mem (taylorRow 0 (nearNode 4) (nearDisplacement 4 0) l.val r) := by
  have he : taylorRowBox 0 4 0 l r = tr0_4_0 l r := by
    fin_cases l
    · exact tr0_4_0_0_calc_x r
    · exact tr0_4_0_1_calc_x r
    · exact tr0_4_0_2_calc_x r
    · exact tr0_4_0_3_calc_x r
    · exact tr0_4_0_4_calc_x r
    · exact tr0_4_0_5_calc_x r
    · exact tr0_4_0_6_calc_x r
    · exact tr0_4_0_7_calc_x r
    · exact tr0_4_0_8_calc_x r
    · exact tr0_4_0_9_calc_x r
    · exact tr0_4_0_10_calc_x r
    · exact tr0_4_0_11_calc_x r
    · exact tr0_4_0_12_calc_x r
    · exact tr0_4_0_13_calc_x r
    · exact tr0_4_0_14_calc_x r
    · exact tr0_4_0_15_calc_x r
    · exact tr0_4_0_16_calc_x r
    · exact tr0_4_0_17_calc_x r
    · exact tr0_4_0_18_calc_x r
    · exact tr0_4_0_19_calc r
    · exact tr0_4_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 4 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_4_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_4_0_mem_x_oai
