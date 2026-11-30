-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:53:40.267198+00:00
-- url     : https://prove2.me/submissions/818ea134-e6c9-41b4-abdd-633f8d4cacee

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_e5.hex_7b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_12_calc_x
import Theorems.hex_ba.hex_3f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_13_calc_x
import Theorems.hex_d9.hex_8b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_14_calc_x
import Theorems.hex_0f.hex_0f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_15_calc_x
import Theorems.hex_be.hex_ec.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_16_calc_x
import Theorems.hex_e0.hex_9f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_17_calc_x
import Theorems.hex_13.hex_7f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_18_calc_x
import Theorems.hex_9b.hex_d5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_19_calc_x
import Theorems.hex_e0.hex_d1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_1_calc_x
import Theorems.hex_e9.hex_8e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_20_calc_x
import Theorems.hex_6d.hex_42.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_2_calc_x
import Theorems.hex_75.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_3_calc_x
import Theorems.hex_a4.hex_0a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_4_calc_x
import Theorems.hex_1c.hex_a7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_5_calc_x
import Theorems.hex_12.hex_31.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_6_calc_x
import Theorems.hex_32.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_7_calc_x
import Theorems.hex_61.hex_2f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_8_calc_x
import Theorems.hex_14.hex_48.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_3_1_0_calc (r : Fin 8) : taylorRowBox 1 3 1 0 r = tr1_3_1_0 r := by
  revert r
  decide +kernel
lemma tr1_3_1_10_calc (r : Fin 8) : taylorRowBox 1 3 1 10 r = tr1_3_1_10 r := by
  revert r
  decide +kernel
lemma tr1_3_1_11_calc (r : Fin 8) : taylorRowBox 1 3 1 11 r = tr1_3_1_11 r := by
  revert r
  decide +kernel
lemma tr1_3_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_3_1 l r).Mem (taylorRow 1 (nearNode 3) (nearDisplacement 3 1) l.val r) := by
  have he : taylorRowBox 1 3 1 l r = tr1_3_1 l r := by
    fin_cases l
    · exact tr1_3_1_0_calc r
    · exact tr1_3_1_1_calc_x r
    · exact tr1_3_1_2_calc_x r
    · exact tr1_3_1_3_calc_x r
    · exact tr1_3_1_4_calc_x r
    · exact tr1_3_1_5_calc_x r
    · exact tr1_3_1_6_calc_x r
    · exact tr1_3_1_7_calc_x r
    · exact tr1_3_1_8_calc_x r
    · exact tr1_3_1_9_calc_x r
    · exact tr1_3_1_10_calc r
    · exact tr1_3_1_11_calc r
    · exact tr1_3_1_12_calc_x r
    · exact tr1_3_1_13_calc_x r
    · exact tr1_3_1_14_calc_x r
    · exact tr1_3_1_15_calc_x r
    · exact tr1_3_1_16_calc_x r
    · exact tr1_3_1_17_calc_x r
    · exact tr1_3_1_18_calc_x r
    · exact tr1_3_1_19_calc_x r
    · exact tr1_3_1_20_calc_x r
  rw [← he]
  exact taylorRowBox_mem_x 1 3 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_mem_x_oai
