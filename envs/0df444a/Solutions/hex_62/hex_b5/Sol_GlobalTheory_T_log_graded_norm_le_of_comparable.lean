-- Prove2me | solution 1 for GlobalTheory.T.log_graded_norm_le_of_comparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:40:01.337488+00:00
-- url     : https://prove2.me/submissions/c533aa5c-9514-4479-84ce-d4082df1c0c2

import Mathlib
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_9e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparableStatement
import Theorems.hex_0c.hex_d4.Thm_GlobalTheory_GradedNorm_Comparable_graded_log_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℝ), 1 ≤ m → A.PosDef → B.PosDef → (((m : ℂ) • B) - A).PosSemidef → (((m : ℂ) • A) - B).PosSemidef → ∀ i : Fin n, |Real.log (GlobalTheory.GradedNorm.grSq A i) - Real.log (GlobalTheory.GradedNorm.grSq B i)| ≤ 2 * n * Real.log m := by
  first | exact @GlobalTheory.GradedNorm.Comparable.graded_log_bound | exact GlobalTheory.GradedNorm.Comparable.graded_log_bound | (intros; apply GlobalTheory.GradedNorm.Comparable.graded_log_bound <;> assumption)
end _root_.GlobalTheory.T
