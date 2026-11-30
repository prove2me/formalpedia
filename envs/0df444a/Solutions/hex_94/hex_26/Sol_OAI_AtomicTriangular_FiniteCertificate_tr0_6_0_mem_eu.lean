-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:10:10.109308+00:00
-- url     : https://prove2.me/submissions/5d76e978-81fc-4d4e-b511-ca38871b0657

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_9c.hex_ff.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_0_calc_eu
import Theorems.hex_67.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_10_calc_eu
import Theorems.hex_5b.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_11_calc_eu
import Theorems.hex_5a.hex_a5.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_12_calc_eu
import Theorems.hex_47.hex_36.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_13_calc_eu
import Theorems.hex_ea.hex_e8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_14_calc_eu
import Theorems.hex_f7.hex_3c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_15_calc_eu
import Theorems.hex_b2.hex_95.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_16_calc_eu
import Theorems.hex_27.hex_e7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_17_calc_eu
import Theorems.hex_9f.hex_a0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_18_calc_eu
import Theorems.hex_0a.hex_a2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_1_calc_eu
import Theorems.hex_92.hex_2a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_2_calc_eu
import Theorems.hex_ef.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_3_calc_eu
import Theorems.hex_22.hex_83.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_4_calc_eu
import Theorems.hex_19.hex_4b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_5_calc_eu
import Theorems.hex_f1.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_6_calc_eu
import Theorems.hex_ad.hex_b4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_7_calc_eu
import Theorems.hex_92.hex_cf.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_8_calc_eu
import Theorems.hex_27.hex_11.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_6_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows06
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_6_0_19_calc (r : Fin 8) : taylorRowBox 0 6 0 19 r = tr0_6_0_19 r := by
  revert r
  decide +kernel
lemma tr0_6_0_20_calc (r : Fin 8) : taylorRowBox 0 6 0 20 r = tr0_6_0_20 r := by
  revert r
  decide +kernel
lemma tr0_6_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_6_0 l r).Mem (taylorRow 0 (nearNode 6) (nearDisplacement 6 0) l.val r) := by
  have he : taylorRowBox 0 6 0 l r = tr0_6_0 l r := by
    fin_cases l
    · exact tr0_6_0_0_calc_eu r
    · exact tr0_6_0_1_calc_eu r
    · exact tr0_6_0_2_calc_eu r
    · exact tr0_6_0_3_calc_eu r
    · exact tr0_6_0_4_calc_eu r
    · exact tr0_6_0_5_calc_eu r
    · exact tr0_6_0_6_calc_eu r
    · exact tr0_6_0_7_calc_eu r
    · exact tr0_6_0_8_calc_eu r
    · exact tr0_6_0_9_calc_eu r
    · exact tr0_6_0_10_calc_eu r
    · exact tr0_6_0_11_calc_eu r
    · exact tr0_6_0_12_calc_eu r
    · exact tr0_6_0_13_calc_eu r
    · exact tr0_6_0_14_calc_eu r
    · exact tr0_6_0_15_calc_eu r
    · exact tr0_6_0_16_calc_eu r
    · exact tr0_6_0_17_calc_eu r
    · exact tr0_6_0_18_calc_eu r
    · exact tr0_6_0_19_calc r
    · exact tr0_6_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 6 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_mem_eu_oai
