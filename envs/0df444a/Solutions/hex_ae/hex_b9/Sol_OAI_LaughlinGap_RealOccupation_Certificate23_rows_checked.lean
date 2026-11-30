-- Prove2me | solution 1 for OAI.LaughlinGap.RealOccupation.Certificate23.rows_checked
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T03:47:05.284282+00:00
-- url     : https://prove2.me/submissions/53cce460-71ea-4d00-8919-6d3ca0ef829e

import Mathlib
import Definitions.hex_54.hex_e9.Def_OAIQ030L028

section
-- module Solutions.OAIQ030_LG.LaughlinGap_CachedIntegerRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Cached Integer Rows. -/

noncomputable section


namespace LaughlinGap.RealOccupation
open scoped BigOperators

lemma exactFourEval_table (D : ℕ) (S : Fin ((D+1)/2) → Fin 8 → Fin 9 → Fin 9 → ℤ)
    (hS : ∀ u a i k, fourSumInteger a D (2*u.val+1) i k = S u a i k)
    (u v : Fin ((D+1)/2)) :
    exactFourEval D (2*u.val+1) (2*v.val+1) = integerTableEval D S u v := by
  simp only [exactFourEval,exactFourInteger,integerTableEval,hS]

end LaughlinGap.RealOccupation

end

end OAI
end

section
-- module Solutions.OAIQ030_LG.LaughlinGap_CheckedTables
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Checked Tables. -/

noncomputable section


namespace LaughlinGap.Arithmetic

lemma checkMatrix_sound {n m : ℕ} {α : Type*} [DecidableEq α]
    (A B : Fin n → Fin m → α) (h : checkMatrix A B = true) : ∀ i j, A i j = B i j := by
  intro i j
  unfold checkMatrix at h
  have hh := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_finRange j))

end LaughlinGap.Arithmetic

namespace LaughlinGap.Arithmetic

lemma checkVector_sound {n : ℕ} {α : Type*} [DecidableEq α]
    (A B : Fin n → α) (h : checkVector A B = true) : ∀ i, A i = B i := by
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

end LaughlinGap.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ030_LG.LaughlinGap_SumTable23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sum Table23. -/

noncomputable section


namespace LaughlinGap.RealOccupation
open scoped BigOperators
namespace SumTable23

lemma s_0_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 1 i k = s_0_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 1 i k = s_0_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 1 i k = s_0_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 1 i k = s_0_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 1 i k = s_0_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 1 i k = s_0_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 1 i k = s_0_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_0_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 1 i k = s_0_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 3 i k = s_1_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 3 i k = s_1_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 3 i k = s_1_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 3 i k = s_1_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 3 i k = s_1_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 3 i k = s_1_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 3 i k = s_1_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_1_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 3 i k = s_1_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 5 i k = s_2_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 5 i k = s_2_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 5 i k = s_2_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 5 i k = s_2_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 5 i k = s_2_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 5 i k = s_2_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 5 i k = s_2_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_2_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 5 i k = s_2_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 7 i k = s_3_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 7 i k = s_3_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 7 i k = s_3_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 7 i k = s_3_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 7 i k = s_3_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 7 i k = s_3_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 7 i k = s_3_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_3_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 7 i k = s_3_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 9 i k = s_4_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 9 i k = s_4_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 9 i k = s_4_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 9 i k = s_4_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 9 i k = s_4_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 9 i k = s_4_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 9 i k = s_4_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_4_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 9 i k = s_4_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 11 i k = s_5_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 11 i k = s_5_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 11 i k = s_5_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 11 i k = s_5_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 11 i k = s_5_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 11 i k = s_5_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 11 i k = s_5_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_5_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 11 i k = s_5_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 13 i k = s_6_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 13 i k = s_6_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 13 i k = s_6_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 13 i k = s_6_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 13 i k = s_6_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 13 i k = s_6_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 13 i k = s_6_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_6_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 13 i k = s_6_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 15 i k = s_7_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 15 i k = s_7_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 15 i k = s_7_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 15 i k = s_7_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 15 i k = s_7_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 15 i k = s_7_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 15 i k = s_7_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_7_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 15 i k = s_7_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 17 i k = s_8_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 17 i k = s_8_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 17 i k = s_8_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 17 i k = s_8_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 17 i k = s_8_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 17 i k = s_8_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 17 i k = s_8_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_8_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 17 i k = s_8_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 19 i k = s_9_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 19 i k = s_9_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 19 i k = s_9_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 19 i k = s_9_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 19 i k = s_9_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 19 i k = s_9_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 19 i k = s_9_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_9_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 19 i k = s_9_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 21 i k = s_10_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 21 i k = s_10_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 21 i k = s_10_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 21 i k = s_10_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 21 i k = s_10_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 21 i k = s_10_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 21 i k = s_10_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_10_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 21 i k = s_10_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_0_checked : ∀ i k : Fin 9, fourSumInteger 0 23 23 i k = s_11_0 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_1_checked : ∀ i k : Fin 9, fourSumInteger 1 23 23 i k = s_11_1 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_2_checked : ∀ i k : Fin 9, fourSumInteger 2 23 23 i k = s_11_2 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_3_checked : ∀ i k : Fin 9, fourSumInteger 3 23 23 i k = s_11_3 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_4_checked : ∀ i k : Fin 9, fourSumInteger 4 23 23 i k = s_11_4 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_5_checked : ∀ i k : Fin 9, fourSumInteger 5 23 23 i k = s_11_5 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_6_checked : ∀ i k : Fin 9, fourSumInteger 6 23 23 i k = s_11_6 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma s_11_7_checked : ∀ i k : Fin 9, fourSumInteger 7 23 23 i k = s_11_7 i k := by
  apply Arithmetic.checkMatrix_sound
  decide +kernel

lemma sums_checked : ∀ u : Fin 12, ∀ a i k, fourSumInteger a 23 (2*u.val+1) i k = sums u a i k := by
  intro u a i k
  fin_cases u <;> fin_cases a
  · exact s_0_0_checked i k
  · exact s_0_1_checked i k
  · exact s_0_2_checked i k
  · exact s_0_3_checked i k
  · exact s_0_4_checked i k
  · exact s_0_5_checked i k
  · exact s_0_6_checked i k
  · exact s_0_7_checked i k
  · exact s_1_0_checked i k
  · exact s_1_1_checked i k
  · exact s_1_2_checked i k
  · exact s_1_3_checked i k
  · exact s_1_4_checked i k
  · exact s_1_5_checked i k
  · exact s_1_6_checked i k
  · exact s_1_7_checked i k
  · exact s_2_0_checked i k
  · exact s_2_1_checked i k
  · exact s_2_2_checked i k
  · exact s_2_3_checked i k
  · exact s_2_4_checked i k
  · exact s_2_5_checked i k
  · exact s_2_6_checked i k
  · exact s_2_7_checked i k
  · exact s_3_0_checked i k
  · exact s_3_1_checked i k
  · exact s_3_2_checked i k
  · exact s_3_3_checked i k
  · exact s_3_4_checked i k
  · exact s_3_5_checked i k
  · exact s_3_6_checked i k
  · exact s_3_7_checked i k
  · exact s_4_0_checked i k
  · exact s_4_1_checked i k
  · exact s_4_2_checked i k
  · exact s_4_3_checked i k
  · exact s_4_4_checked i k
  · exact s_4_5_checked i k
  · exact s_4_6_checked i k
  · exact s_4_7_checked i k
  · exact s_5_0_checked i k
  · exact s_5_1_checked i k
  · exact s_5_2_checked i k
  · exact s_5_3_checked i k
  · exact s_5_4_checked i k
  · exact s_5_5_checked i k
  · exact s_5_6_checked i k
  · exact s_5_7_checked i k
  · exact s_6_0_checked i k
  · exact s_6_1_checked i k
  · exact s_6_2_checked i k
  · exact s_6_3_checked i k
  · exact s_6_4_checked i k
  · exact s_6_5_checked i k
  · exact s_6_6_checked i k
  · exact s_6_7_checked i k
  · exact s_7_0_checked i k
  · exact s_7_1_checked i k
  · exact s_7_2_checked i k
  · exact s_7_3_checked i k
  · exact s_7_4_checked i k
  · exact s_7_5_checked i k
  · exact s_7_6_checked i k
  · exact s_7_7_checked i k
  · exact s_8_0_checked i k
  · exact s_8_1_checked i k
  · exact s_8_2_checked i k
  · exact s_8_3_checked i k
  · exact s_8_4_checked i k
  · exact s_8_5_checked i k
  · exact s_8_6_checked i k
  · exact s_8_7_checked i k
  · exact s_9_0_checked i k
  · exact s_9_1_checked i k
  · exact s_9_2_checked i k
  · exact s_9_3_checked i k
  · exact s_9_4_checked i k
  · exact s_9_5_checked i k
  · exact s_9_6_checked i k
  · exact s_9_7_checked i k
  · exact s_10_0_checked i k
  · exact s_10_1_checked i k
  · exact s_10_2_checked i k
  · exact s_10_3_checked i k
  · exact s_10_4_checked i k
  · exact s_10_5_checked i k
  · exact s_10_6_checked i k
  · exact s_10_7_checked i k
  · exact s_11_0_checked i k
  · exact s_11_1_checked i k
  · exact s_11_2_checked i k
  · exact s_11_3_checked i k
  · exact s_11_4_checked i k
  · exact s_11_5_checked i k
  · exact s_11_6_checked i k
  · exact s_11_7_checked i k
end SumTable23
end LaughlinGap.RealOccupation

end

end OAI
end

section
-- module Solutions.OAIQ030_LG.LaughlinGap_Certificate23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Certificate23. -/

noncomputable section


namespace LaughlinGap.RealOccupation
open scoped BigOperators ComplexOrder
open Spin
namespace Certificate23

lemma rows_table_checked_0 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (0 : Fin 12) v = Y 0 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_1 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (1 : Fin 12) v = Y 1 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_2 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (2 : Fin 12) v = Y 2 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_3 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (3 : Fin 12) v = Y 3 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_4 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (4 : Fin 12) v = Y 4 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_5 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (5 : Fin 12) v = Y 5 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_6 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (6 : Fin 12) v = Y 6 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_7 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (7 : Fin 12) v = Y 7 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_8 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (8 : Fin 12) v = Y 8 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_9 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (9 : Fin 12) v = Y 9 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_10 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (10 : Fin 12) v = Y 10 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked_11 : ∀ v : Fin 12, integerTableEval 23 SumTable23.sums (11 : Fin 12) v = Y 11 v := by
  apply Arithmetic.checkVector_sound
  decide +kernel
lemma rows_table_checked : ∀ u : Fin 12, ∀ v : Fin 12, integerTableEval 23 SumTable23.sums u v = Y u v := by
  intro u
  fin_cases u
  · exact rows_table_checked_0
  · exact rows_table_checked_1
  · exact rows_table_checked_2
  · exact rows_table_checked_3
  · exact rows_table_checked_4
  · exact rows_table_checked_5
  · exact rows_table_checked_6
  · exact rows_table_checked_7
  · exact rows_table_checked_8
  · exact rows_table_checked_9
  · exact rows_table_checked_10
  · exact rows_table_checked_11
lemma rows_checked_oai (u v : Fin 12) : exactFourEval 23 (2*u.val+1) (2*v.val+1) = Y u v := by
  rw [exactFourEval_table 23 SumTable23.sums SumTable23.sums_checked]
  exact rows_table_checked u v
end Certificate23
end LaughlinGap.RealOccupation

end

end OAI
end

theorem solution : type_of% @OAI.LaughlinGap.RealOccupation.Certificate23.rows_checked_oai := @OAI.LaughlinGap.RealOccupation.Certificate23.rows_checked_oai
