-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:58:21.348191+00:00
-- url     : https://prove2.me/submissions/96a6bbfe-a87f-40cd-986c-0c1739f3e7ba

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_62.hex_a2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_0_calc_x
import Theorems.hex_b5.hex_8c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_10_calc_x
import Theorems.hex_83.hex_95.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_11_calc_x
import Theorems.hex_4e.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_12_calc_x
import Theorems.hex_65.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_13_calc_x
import Theorems.hex_33.hex_cd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_14_calc_x
import Theorems.hex_2c.hex_14.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_15_calc_x
import Theorems.hex_97.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_16_calc_x
import Theorems.hex_69.hex_27.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_1_calc_x
import Theorems.hex_e3.hex_b2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_2_calc_x
import Theorems.hex_0e.hex_3a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_3_calc_x
import Theorems.hex_3d.hex_3a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_4_calc_x
import Theorems.hex_ef.hex_c7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_5_calc_x
import Theorems.hex_83.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_6_calc_x
import Theorems.hex_f8.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_7_calc_x
import Theorems.hex_d4.hex_84.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_8_calc_x
import Theorems.hex_b1.hex_c3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows01
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_1_1_17_calc (r : Fin 8) : taylorRowBox 0 1 1 17 r = tr0_1_1_17 r := by
  revert r
  decide +kernel
lemma tr0_1_1_18_calc (r : Fin 8) : taylorRowBox 0 1 1 18 r = tr0_1_1_18 r := by
  revert r
  decide +kernel
lemma tr0_1_1_19_calc (r : Fin 8) : taylorRowBox 0 1 1 19 r = tr0_1_1_19 r := by
  revert r
  decide +kernel
lemma tr0_1_1_20_calc (r : Fin 8) : taylorRowBox 0 1 1 20 r = tr0_1_1_20 r := by
  revert r
  decide +kernel
lemma tr0_1_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_1_1 l r).Mem (taylorRow 0 (nearNode 1) (nearDisplacement 1 1) l.val r) := by
  have he : taylorRowBox 0 1 1 l r = tr0_1_1 l r := by
    fin_cases l
    · exact tr0_1_1_0_calc_x r
    · exact tr0_1_1_1_calc_x r
    · exact tr0_1_1_2_calc_x r
    · exact tr0_1_1_3_calc_x r
    · exact tr0_1_1_4_calc_x r
    · exact tr0_1_1_5_calc_x r
    · exact tr0_1_1_6_calc_x r
    · exact tr0_1_1_7_calc_x r
    · exact tr0_1_1_8_calc_x r
    · exact tr0_1_1_9_calc_x r
    · exact tr0_1_1_10_calc_x r
    · exact tr0_1_1_11_calc_x r
    · exact tr0_1_1_12_calc_x r
    · exact tr0_1_1_13_calc_x r
    · exact tr0_1_1_14_calc_x r
    · exact tr0_1_1_15_calc_x r
    · exact tr0_1_1_16_calc_x r
    · exact tr0_1_1_17_calc r
    · exact tr0_1_1_18_calc r
    · exact tr0_1_1_19_calc r
    · exact tr0_1_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 1 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_1_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_1_1_mem_x_oai
