-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.minusBlockBox_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:00:07.966169+00:00
-- url     : https://prove2.me/submissions/0ed33674-45ca-4c43-ad37-936d803cc73f

import Mathlib
import Definitions.hex_29.hex_38.Def_OAIQ334E009
import Theorems.hex_5b.hex_92.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetBox_mem_eu
import Theorems.hex_f1.hex_69.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow0_mem_eu
import Theorems.hex_6f.hex_4b.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow10_mem_eu
import Theorems.hex_29.hex_85.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow11_mem_eu
import Theorems.hex_94.hex_d7.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow12_mem_eu
import Theorems.hex_63.hex_2d.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow13_mem_eu
import Theorems.hex_d4.hex_95.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow15_mem_eu
import Theorems.hex_c0.hex_34.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow1_mem_eu
import Theorems.hex_90.hex_0c.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow2_mem_eu
import Theorems.hex_93.hex_a5.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow3_mem_eu
import Theorems.hex_1b.hex_e2.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow4_mem_eu
import Theorems.hex_6d.hex_af.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow5_mem_eu
import Theorems.hex_f3.hex_de.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow6_mem_eu
import Theorems.hex_ae.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow7_mem_eu
import Theorems.hex_ad.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow8_mem_eu
import Theorems.hex_ed.hex_45.Thm_OAI_AtomicTriangular_FiniteCertificate_fullJetRow9_mem_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Certificate_JetMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma fullJetRow14_calc (col : Fin 23) : fullJetBox 14 col = fullJetRow14 col := by
  revert col
  decide +kernel
lemma fullJetRow14_mem (col : Fin 23) : (fullJetRow14 col).Mem (fullJetMatrix 14 col) := by
  rw [← fullJetRow14_calc]
  exact fullJetBox_mem_eu 14 col
lemma fullJetRow16_calc (col : Fin 23) : fullJetBox 16 col = fullJetRow16 col := by
  revert col
  decide +kernel
lemma fullJetRow16_mem (col : Fin 23) : (fullJetRow16 col).Mem (fullJetMatrix 16 col) := by
  rw [← fullJetRow16_calc]
  exact fullJetBox_mem_eu 16 col
lemma fullJetRow17_calc (col : Fin 23) : fullJetBox 17 col = fullJetRow17 col := by
  revert col
  decide +kernel
lemma fullJetRow17_mem (col : Fin 23) : (fullJetRow17 col).Mem (fullJetMatrix 17 col) := by
  rw [← fullJetRow17_calc]
  exact fullJetBox_mem_eu 17 col
lemma fullJetRow18_calc (col : Fin 23) : fullJetBox 18 col = fullJetRow18 col := by
  revert col
  decide +kernel
lemma fullJetRow18_mem (col : Fin 23) : (fullJetRow18 col).Mem (fullJetMatrix 18 col) := by
  rw [← fullJetRow18_calc]
  exact fullJetBox_mem_eu 18 col
lemma fullJetRow19_calc (col : Fin 23) : fullJetBox 19 col = fullJetRow19 col := by
  revert col
  decide +kernel
lemma fullJetRow19_mem (col : Fin 23) : (fullJetRow19 col).Mem (fullJetMatrix 19 col) := by
  rw [← fullJetRow19_calc]
  exact fullJetBox_mem_eu 19 col
lemma jetMatrixTable_mem (i : Fin 20) (col : Fin 23) : (jetMatrixTable i col).Mem (fullJetMatrix i col) := by
  fin_cases i
  · exact fullJetRow0_mem_eu col
  · exact fullJetRow1_mem_eu col
  · exact fullJetRow2_mem_eu col
  · exact fullJetRow3_mem_eu col
  · exact fullJetRow4_mem_eu col
  · exact fullJetRow5_mem_eu col
  · exact fullJetRow6_mem_eu col
  · exact fullJetRow7_mem_eu col
  · exact fullJetRow8_mem_eu col
  · exact fullJetRow9_mem_eu col
  · exact fullJetRow10_mem_eu col
  · exact fullJetRow11_mem_eu col
  · exact fullJetRow12_mem_eu col
  · exact fullJetRow13_mem_eu col
  · exact fullJetRow14_mem col
  · exact fullJetRow15_mem_eu col
  · exact fullJetRow16_mem col
  · exact fullJetRow17_mem col
  · exact fullJetRow18_mem col
  · exact fullJetRow19_mem col
lemma RBox_mem (i j : Fin 20) : (RBox i j).Mem (Construction.R i j) := jetMatrixTable_mem i ⟨j.val+2,by omega⟩
end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ334_EU.Triangular_Certificate_MatrixInterval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Interval
open Matrix AtomicTriangular.MatrixBounds

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
omit [Fintype n] in
lemma matrixOne_mem [DecidableEq n] (i j : n) : (matrixOne i j).Mem ((1:Matrix n n ℝ) i j) := by
  simpa only [matrixOne,Matrix.one_apply,Int.cast_ite,Int.cast_zero,Int.cast_one] using
    RI.mem_point (if i=j then 1 else 0)

end AtomicTriangular.Interval
end

end OAI
end

section
-- module Solutions.OAIQ334_EU.Triangular_Certificate_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval AtomicTriangular.MatrixBounds Matrix
lemma minusBlockBox_mem_eu_oai (i j : Fin 20) : (minusBlockBox i j).Mem ((1 - Construction.R) i j) :=
  RI.mem_sub (matrixOne_mem i j) (RBox_mem i j)

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.minusBlockBox_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.minusBlockBox_mem_eu_oai
