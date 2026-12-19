-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_ge_mixture
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:24:03.171941+00:00
-- url     : https://prove2.me/submissions/6968f513-b555-4b5e-8576-a729f4be6dc3

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg

/-- Yao's principle step in the proofs of Theorems 3.4 and 5.1 (arXiv:2604.24517v2, pp. 14 and 21): for
any aggregation function `f`, any class `Π` and any two instances `(Θ_A, π_A), (Θ_B, π_B) ∈ Π` drawn
with probabilities `q` and `1 − q`, the worst-case regret dominates the adversary's average:
`Reg_Π[f] ≥ q L(f | Θ_A, π_A) + (1 − q) L(f | Θ_B, π_B)`. -/
theorem Reg_ge_mixture (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (A B : Instance.{u})
    (hA : P A) (hB : P B) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((q * regret f A + (1 - q) * regret f B : ℝ) : EReal) ≤ Reg f P := by
  have hmax : q * regret f A + (1 - q) * regret f B ≤ max (regret f A) (regret f B) := by
    have h1 : regret f A ≤ max (regret f A) (regret f B) := le_max_left _ _
    have h2 : regret f B ≤ max (regret f A) (regret f B) := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hq0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq1)]
  have hA' : ((regret f A : ℝ) : EReal) ≤ Reg f P := le_iSup₂_of_le A hA le_rfl
  have hB' : ((regret f B : ℝ) : EReal) ≤ Reg f P := le_iSup₂_of_le B hB le_rfl
  calc ((q * regret f A + (1 - q) * regret f B : ℝ) : EReal)
      ≤ ((max (regret f A) (regret f B) : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hmax
    _ ≤ Reg f P := by
      rcases le_total (regret f A) (regret f B) with h | h
      · rw [max_eq_right h]; exact hB'
      · rw [max_eq_left h]; exact hA'

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (A B : Instance.{u})
    (hA : P A) (hB : P B) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((q * regret f A + (1 - q) * regret f B : ℝ) : EReal) ≤ Reg f P :=
  Reg_ge_mixture f P A B hA hB q hq0 hq1
