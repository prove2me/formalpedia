-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:23:43.004199+00:00
-- url     : https://prove2.me/submissions/76b38ec3-1d68-4cca-a16d-f77b51c7ea16

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_40.hex_1b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_0_calc_x
import Theorems.hex_21.hex_28.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_10_calc_x
import Theorems.hex_b8.hex_8b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_11_calc_x
import Theorems.hex_b3.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_12_calc_x
import Theorems.hex_47.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_13_calc_x
import Theorems.hex_31.hex_7c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_14_calc_x
import Theorems.hex_7a.hex_0b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_15_calc_x
import Theorems.hex_d9.hex_13.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_16_calc_x
import Theorems.hex_28.hex_b2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_17_calc_x
import Theorems.hex_48.hex_d6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_18_calc_x
import Theorems.hex_45.hex_a1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_1_calc_x
import Theorems.hex_00.hex_e2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_2_calc_x
import Theorems.hex_59.hex_ab.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_3_calc_x
import Theorems.hex_5a.hex_d3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_4_calc_x
import Theorems.hex_b7.hex_74.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_5_calc_x
import Theorems.hex_7b.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_6_calc_x
import Theorems.hex_2e.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_7_calc_x
import Theorems.hex_4b.hex_43.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_8_calc_x
import Theorems.hex_e1.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_5_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows05
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_5_1_19_calc (r : Fin 8) : taylorRowBox 0 5 1 19 r = tr0_5_1_19 r := by
  revert r
  decide +kernel
lemma tr0_5_1_20_calc (r : Fin 8) : taylorRowBox 0 5 1 20 r = tr0_5_1_20 r := by
  revert r
  decide +kernel
lemma tr0_5_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_5_1 l r).Mem (taylorRow 0 (nearNode 5) (nearDisplacement 5 1) l.val r) := by
  have he : taylorRowBox 0 5 1 l r = tr0_5_1 l r := by
    fin_cases l
    · exact tr0_5_1_0_calc_x r
    · exact tr0_5_1_1_calc_x r
    · exact tr0_5_1_2_calc_x r
    · exact tr0_5_1_3_calc_x r
    · exact tr0_5_1_4_calc_x r
    · exact tr0_5_1_5_calc_x r
    · exact tr0_5_1_6_calc_x r
    · exact tr0_5_1_7_calc_x r
    · exact tr0_5_1_8_calc_x r
    · exact tr0_5_1_9_calc_x r
    · exact tr0_5_1_10_calc_x r
    · exact tr0_5_1_11_calc_x r
    · exact tr0_5_1_12_calc_x r
    · exact tr0_5_1_13_calc_x r
    · exact tr0_5_1_14_calc_x r
    · exact tr0_5_1_15_calc_x r
    · exact tr0_5_1_16_calc_x r
    · exact tr0_5_1_17_calc_x r
    · exact tr0_5_1_18_calc_x r
    · exact tr0_5_1_19_calc r
    · exact tr0_5_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 5 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_5_1_mem_x_oai
