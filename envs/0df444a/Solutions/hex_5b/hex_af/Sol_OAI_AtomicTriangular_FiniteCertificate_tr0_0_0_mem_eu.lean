-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:03:17.583676+00:00
-- url     : https://prove2.me/submissions/5bc6af5a-6a63-462d-80ef-a2439bacf2fc

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_6d.hex_91.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_0_calc_eu
import Theorems.hex_e5.hex_e8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_10_calc_eu
import Theorems.hex_29.hex_81.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_11_calc_eu
import Theorems.hex_aa.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_12_calc_eu
import Theorems.hex_b8.hex_41.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_13_calc_eu
import Theorems.hex_b9.hex_f7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_14_calc_eu
import Theorems.hex_38.hex_83.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_15_calc_eu
import Theorems.hex_6f.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_16_calc_eu
import Theorems.hex_a5.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_17_calc_eu
import Theorems.hex_f1.hex_40.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_18_calc_eu
import Theorems.hex_00.hex_7e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_1_calc_eu
import Theorems.hex_57.hex_54.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_2_calc_eu
import Theorems.hex_e4.hex_6b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_3_calc_eu
import Theorems.hex_30.hex_08.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_4_calc_eu
import Theorems.hex_93.hex_8c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_5_calc_eu
import Theorems.hex_ad.hex_cb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_6_calc_eu
import Theorems.hex_47.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_7_calc_eu
import Theorems.hex_c6.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_8_calc_eu
import Theorems.hex_54.hex_71.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows00
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_0_0_19_calc (r : Fin 8) : taylorRowBox 0 0 0 19 r = tr0_0_0_19 r := by
  revert r
  decide +kernel
lemma tr0_0_0_20_calc (r : Fin 8) : taylorRowBox 0 0 0 20 r = tr0_0_0_20 r := by
  revert r
  decide +kernel
lemma tr0_0_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_0_0 l r).Mem (taylorRow 0 (nearNode 0) (nearDisplacement 0 0) l.val r) := by
  have he : taylorRowBox 0 0 0 l r = tr0_0_0 l r := by
    fin_cases l
    · exact tr0_0_0_0_calc_eu r
    · exact tr0_0_0_1_calc_eu r
    · exact tr0_0_0_2_calc_eu r
    · exact tr0_0_0_3_calc_eu r
    · exact tr0_0_0_4_calc_eu r
    · exact tr0_0_0_5_calc_eu r
    · exact tr0_0_0_6_calc_eu r
    · exact tr0_0_0_7_calc_eu r
    · exact tr0_0_0_8_calc_eu r
    · exact tr0_0_0_9_calc_eu r
    · exact tr0_0_0_10_calc_eu r
    · exact tr0_0_0_11_calc_eu r
    · exact tr0_0_0_12_calc_eu r
    · exact tr0_0_0_13_calc_eu r
    · exact tr0_0_0_14_calc_eu r
    · exact tr0_0_0_15_calc_eu r
    · exact tr0_0_0_16_calc_eu r
    · exact tr0_0_0_17_calc_eu r
    · exact tr0_0_0_18_calc_eu r
    · exact tr0_0_0_19_calc r
    · exact tr0_0_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 0 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_eu_oai
