-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_3_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:52:07.130202+00:00
-- url     : https://prove2.me/submissions/bc47dba9-c660-4380-ade4-bdebdbce8904

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_e7.hex_6a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_0_calc_x
import Theorems.hex_45.hex_4b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_11_calc_x
import Theorems.hex_94.hex_70.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_12_calc_x
import Theorems.hex_eb.hex_05.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_13_calc_x
import Theorems.hex_96.hex_e5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_14_calc_x
import Theorems.hex_21.hex_9c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_15_calc_x
import Theorems.hex_70.hex_a5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_16_calc_x
import Theorems.hex_81.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_17_calc_x
import Theorems.hex_7e.hex_70.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_18_calc_x
import Theorems.hex_63.hex_6b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_19_calc_x
import Theorems.hex_5c.hex_30.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_1_calc_x
import Theorems.hex_80.hex_f6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_20_calc_x
import Theorems.hex_c4.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_2_calc_x
import Theorems.hex_ba.hex_f9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_3_calc_x
import Theorems.hex_c2.hex_67.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_4_calc_x
import Theorems.hex_db.hex_65.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_5_calc_x
import Theorems.hex_91.hex_01.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_6_calc_x
import Theorems.hex_bf.hex_1b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_7_calc_x
import Theorems.hex_58.hex_43.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_3_0_8_calc_x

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

lemma tr1_3_0_9_calc (r : Fin 8) : taylorRowBox 1 3 0 9 r = tr1_3_0_9 r := by
  revert r
  decide +kernel
lemma tr1_3_0_10_calc (r : Fin 8) : taylorRowBox 1 3 0 10 r = tr1_3_0_10 r := by
  revert r
  decide +kernel
lemma tr1_3_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_3_0 l r).Mem (taylorRow 1 (nearNode 3) (nearDisplacement 3 0) l.val r) := by
  have he : taylorRowBox 1 3 0 l r = tr1_3_0 l r := by
    fin_cases l
    · exact tr1_3_0_0_calc_x r
    · exact tr1_3_0_1_calc_x r
    · exact tr1_3_0_2_calc_x r
    · exact tr1_3_0_3_calc_x r
    · exact tr1_3_0_4_calc_x r
    · exact tr1_3_0_5_calc_x r
    · exact tr1_3_0_6_calc_x r
    · exact tr1_3_0_7_calc_x r
    · exact tr1_3_0_8_calc_x r
    · exact tr1_3_0_9_calc r
    · exact tr1_3_0_10_calc r
    · exact tr1_3_0_11_calc_x r
    · exact tr1_3_0_12_calc_x r
    · exact tr1_3_0_13_calc_x r
    · exact tr1_3_0_14_calc_x r
    · exact tr1_3_0_15_calc_x r
    · exact tr1_3_0_16_calc_x r
    · exact tr1_3_0_17_calc_x r
    · exact tr1_3_0_18_calc_x r
    · exact tr1_3_0_19_calc_x r
    · exact tr1_3_0_20_calc_x r
  rw [← he]
  exact taylorRowBox_mem_x 1 3 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_3_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_3_0_mem_x_oai
