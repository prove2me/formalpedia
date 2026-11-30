-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.taylorRowBox_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:25:04.1886+00:00
-- url     : https://prove2.me/submissions/5dd58ab1-ce4b-4863-8c28-9e0c52d4838b

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_f1.hex_99.Thm_OAI_AtomicTriangular_FiniteCertificate_spectrumTable_mem_eu
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_13.hex_4e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_0_mem_eu
import Theorems.hex_19.hex_23.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_1_mem_eu
import Theorems.hex_d2.hex_82.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_2_mem_eu
import Theorems.hex_95.hex_f4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_0_calc_eu
import Theorems.hex_8a.hex_83.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_10_calc_eu
import Theorems.hex_4e.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_11_calc_eu
import Theorems.hex_ee.hex_a9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_12_calc_eu
import Theorems.hex_0f.hex_e3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_13_calc_eu
import Theorems.hex_75.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_14_calc_eu
import Theorems.hex_a8.hex_f9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_15_calc_eu
import Theorems.hex_57.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_1_calc_eu
import Theorems.hex_23.hex_b9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_2_calc_eu
import Theorems.hex_36.hex_9c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_3_calc_eu
import Theorems.hex_34.hex_b2.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_4_calc_eu
import Theorems.hex_33.hex_d5.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_5_calc_eu
import Theorems.hex_f7.hex_f7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_6_calc_eu
import Theorems.hex_4d.hex_44.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_7_calc_eu
import Theorems.hex_2c.hex_b3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_8_calc_eu
import Theorems.hex_df.hex_b0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_9_calc_eu
import Theorems.hex_84.hex_ed.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_4_mem_eu
import Theorems.hex_4b.hex_12.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_5_mem_eu
import Theorems.hex_5e.hex_09.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_6_mem_eu
import Theorems.hex_88.hex_78.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_1_mem_eu
import Theorems.hex_f8.hex_4a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_mem_eu
import Theorems.hex_59.hex_47.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_mem_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Certificate_WaveIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology
open Complex Filter Set

noncomputable section
open scoped BigOperators

namespace AtomicTriangular.Interval

lemma RI.mem_pow {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [RI.pow] using RI.mem_point 1
  | succ n ih => simpa [RI.pow,pow_succ] using RI.mem_mul ih hx

end AtomicTriangular.Interval

end
end

end OAI
end

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave003
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_3_16_calc (j : Fin 31) : taylorWaveBox 0 0 3 16 j = tw0_0_3_16 j := by
  revert j
  decide +kernel
lemma tw0_0_3_17_calc (j : Fin 31) : taylorWaveBox 0 0 3 17 j = tw0_0_3_17 j := by
  revert j
  decide +kernel
lemma tw0_0_3_18_calc (j : Fin 31) : taylorWaveBox 0 0 3 18 j = tw0_0_3_18 j := by
  revert j
  decide +kernel
lemma tw0_0_3_19_calc (j : Fin 31) : taylorWaveBox 0 0 3 19 j = tw0_0_3_19 j := by
  revert j
  decide +kernel
lemma tw0_0_3_20_calc (j : Fin 31) : taylorWaveBox 0 0 3 20 j = tw0_0_3_20 j := by
  revert j
  decide +kernel
lemma tw0_0_3_mem (l : Fin 21) (j : Fin 31) : (tw0_0_3 l j).Mem (taylorWave 0 0 (nearNode 3) l.val (frequency j)) := by
  have he : taylorWaveBox 0 0 3 l j = tw0_0_3 l j := by
    fin_cases l
    · exact tw0_0_3_0_calc_eu j
    · exact tw0_0_3_1_calc_eu j
    · exact tw0_0_3_2_calc_eu j
    · exact tw0_0_3_3_calc_eu j
    · exact tw0_0_3_4_calc_eu j
    · exact tw0_0_3_5_calc_eu j
    · exact tw0_0_3_6_calc_eu j
    · exact tw0_0_3_7_calc_eu j
    · exact tw0_0_3_8_calc_eu j
    · exact tw0_0_3_9_calc_eu j
    · exact tw0_0_3_10_calc_eu j
    · exact tw0_0_3_11_calc_eu j
    · exact tw0_0_3_12_calc_eu j
    · exact tw0_0_3_13_calc_eu j
    · exact tw0_0_3_14_calc_eu j
    · exact tw0_0_3_15_calc_eu j
    · exact tw0_0_3_16_calc j
    · exact tw0_0_3_17_calc j
    · exact tw0_0_3_18_calc j
    · exact tw0_0_3_19_calc j
    · exact tw0_0_3_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 0 0 3 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave00
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_mem (n : Fin 7) (l : Fin 21) (j : Fin 31) : (tw0_0 n l j).Mem (taylorWave 0 0 (nearNode n) l.val (frequency j)) := by
  fin_cases n
  · exact tw0_0_0_mem_eu l j
  · exact tw0_0_1_mem_eu l j
  · exact tw0_0_2_mem_eu l j
  · exact tw0_0_3_mem l j
  · exact tw0_0_4_mem_eu l j
  · exact tw0_0_5_mem_eu l j
  · exact tw0_0_6_mem_eu l j
end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRowsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma taylorWaveTable_mem (q br : Fin 2) (n : Fin 7) (l : Fin 21) (j : Fin 31) :
    (taylorWaveTable q br n l j).Mem (taylorWave q br (nearNode n) l.val (frequency j)) := by
  fin_cases q <;> fin_cases br
  · exact tw0_0_mem n l j
  · exact tw0_1_mem_eu n l j
  · exact tw1_0_mem_eu n l j
  · exact tw1_1_mem_eu n l j

lemma nearDisplacementBox_mem (n : Fin 7) (y : Fin 2) :
    (nearDisplacementBox n y).Mem (nearDisplacement n y) := by
  exact RI.mem_divNat (RI.mem_point _) (by norm_num)
lemma taylorRowBox_mem_eu_oai (side : Fin 2) (n : Fin 7) (y : Fin 2) (l : Fin 21) (r : Fin 8) :
    (taylorRowBox side n y l r).Mem
      (taylorRow side (nearNode n) (nearDisplacement n y) l.val r) := by
  exact RI.mem_mul (RI.mem_pow (nearDisplacementBox_mem n y) l.val)
    (CI.mem_sum (fun q => CI.mem_sum (fun j => CI.mem_add
      (CI.mem_mul (spectrumTable_mem_eu side q j r) (taylorWaveTable_mem q 0 n l j))
      (CI.mem_mul (spectrumTable_mem_eu (otherSide side) q j r) (taylorWaveTable_mem q 1 n l j))))).1

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.taylorRowBox_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.taylorRowBox_mem_eu_oai
