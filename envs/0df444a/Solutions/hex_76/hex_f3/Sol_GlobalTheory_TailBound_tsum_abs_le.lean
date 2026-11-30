-- Prove2me | solution 1 for GlobalTheory.TailBound.tsum_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:09.179788+00:00
-- url     : https://prove2.me/submissions/34b31ad3-426f-4ccc-b9b7-7718c17e161f

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
namespace GlobalTheory.TailBound
theorem _root_.solution (x m : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (hm : 0 ≤ m) (F : ℕ → ℝ)
    (hF : ∀ n, |F n| ≤ x ^ (n + 1) * m) : ∑' n, |F n| ≤ 2 * x * m := by
  have h1 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n * (x * m)) (2 * (x * m)) :=
    hasSum_geometric_two.mul_right _
  have h2 : ∀ n, ‖|F n|‖ ≤ (1 / 2 : ℝ) ^ n * (x * m) := by
    intro n
    rw [Real.norm_eq_abs, abs_abs]
    refine (hF n).trans ?_
    have : x ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hx hx2 n
    calc x ^ (n + 1) * m = x ^ n * (x * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg hx hm)
  have h3 := tsum_of_norm_bounded h1 h2
  calc ∑' n, |F n| ≤ ‖∑' n, |F n|‖ := Real.le_norm_self _
    _ ≤ 2 * (x * m) := h3
    _ = _ := by ring
end GlobalTheory.TailBound
