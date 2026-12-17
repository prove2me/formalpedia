-- Prove2me | solution 1 for ContractMechDesigner.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:11:37.997358+00:00
-- url     : https://prove2.me/submissions/5e602e69-abcc-460e-8c15-ac38a259fe09

import Theorems.hex_0d.hex_bc.Thm_ContractMechDesigner_theorem_4_1_upper
import Theorems.hex_25.hex_b1.Thm_ContractMechDesigner_theorem_4_1_lower

open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution :
    (∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (I : Instance n m) (r w wbar κ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        0 < n → Assumption23 μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
        μ.support = Icc w wbar → 0 < w → w ≤ wbar → wbar ≤ r → 1 ≤ κ → wbar ≤ κ * w →
        secondBest μ n ≤ C * (1 + Real.log κ) * optimalPayoff I ∧
          firstBest μ n ≤ C * (1 + Real.log κ) ^ 2 * optimalPayoff I) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ (n m : ℕ) (I : Instance n m) (r w wbar : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        μ.support = Icc w wbar ∧ 0 < w ∧ w ≤ wbar ∧ wbar ≤ r ∧ wbar ≤ κ * w ∧
        c * Real.log κ * optimalPayoff I ≤ secondBest μ n ∧
        c * Real.log κ ^ 2 * optimalPayoff I ≤ firstBest μ n) :=
  ⟨theorem_4_1_upper, theorem_4_1_lower⟩
