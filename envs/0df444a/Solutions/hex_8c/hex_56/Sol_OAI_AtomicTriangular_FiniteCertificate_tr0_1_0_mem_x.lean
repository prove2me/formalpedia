-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:55:37.877191+00:00
-- url     : https://prove2.me/submissions/529c08f0-faf4-4871-981c-4f617800c012

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_89.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_0_calc_x
import Theorems.hex_da.hex_4e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_10_calc_x
import Theorems.hex_cd.hex_c6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_11_calc_x
import Theorems.hex_2e.hex_42.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_12_calc_x
import Theorems.hex_bf.hex_36.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_13_calc_x
import Theorems.hex_eb.hex_26.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_14_calc_x
import Theorems.hex_90.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_15_calc_x
import Theorems.hex_c1.hex_88.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_16_calc_x
import Theorems.hex_95.hex_d7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_17_calc_x
import Theorems.hex_46.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_18_calc_x
import Theorems.hex_76.hex_25.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_1_calc_x
import Theorems.hex_8a.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_2_calc_x
import Theorems.hex_de.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_3_calc_x
import Theorems.hex_2a.hex_50.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_4_calc_x
import Theorems.hex_09.hex_ba.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_5_calc_x
import Theorems.hex_a4.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_6_calc_x
import Theorems.hex_4a.hex_1c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_7_calc_x
import Theorems.hex_ff.hex_06.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_8_calc_x
import Theorems.hex_bb.hex_21.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_9_calc_x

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

lemma tr0_1_0_19_calc (r : Fin 8) : taylorRowBox 0 1 0 19 r = tr0_1_0_19 r := by
  revert r
  decide +kernel
lemma tr0_1_0_20_calc (r : Fin 8) : taylorRowBox 0 1 0 20 r = tr0_1_0_20 r := by
  revert r
  decide +kernel
lemma tr0_1_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_1_0 l r).Mem (taylorRow 0 (nearNode 1) (nearDisplacement 1 0) l.val r) := by
  have he : taylorRowBox 0 1 0 l r = tr0_1_0 l r := by
    fin_cases l
    · exact tr0_1_0_0_calc_x r
    · exact tr0_1_0_1_calc_x r
    · exact tr0_1_0_2_calc_x r
    · exact tr0_1_0_3_calc_x r
    · exact tr0_1_0_4_calc_x r
    · exact tr0_1_0_5_calc_x r
    · exact tr0_1_0_6_calc_x r
    · exact tr0_1_0_7_calc_x r
    · exact tr0_1_0_8_calc_x r
    · exact tr0_1_0_9_calc_x r
    · exact tr0_1_0_10_calc_x r
    · exact tr0_1_0_11_calc_x r
    · exact tr0_1_0_12_calc_x r
    · exact tr0_1_0_13_calc_x r
    · exact tr0_1_0_14_calc_x r
    · exact tr0_1_0_15_calc_x r
    · exact tr0_1_0_16_calc_x r
    · exact tr0_1_0_17_calc_x r
    · exact tr0_1_0_18_calc_x r
    · exact tr0_1_0_19_calc r
    · exact tr0_1_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 1 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_x_oai
