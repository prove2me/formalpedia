-- Prove2me | solution 1 for BilateralProfitPaper.main_results
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:29:25.699968+00:00
-- url     : https://prove2.me/submissions/60ac6c48-d962-4bbb-b810-5d1345bea2da

import Mathlib
import Definitions.hex_90.hex_42.Def_BilateralProfit_Algorithm1
import Definitions.hex_53.hex_a7.Def_BilateralProfitMHR_Model
import Definitions.hex_b2.hex_7b.Def_BilateralProfitRegular_Stochastic
import Definitions.hex_63.hex_9a.Def_BilateralProfitLB_Stochastic
import Theorems.hex_d0.hex_8c.Thm_BilateralProfit_theorem_4_1_regret_bound
import Theorems.hex_ff.hex_11.Thm_BilateralProfitMHR_theorem_5_1_regret_bound
import Theorems.hex_b8.hex_fd.Thm_BilateralProfitRegular_theorem_6_1_regret_bound
import Theorems.hex_fe.hex_8b.Thm_BilateralProfitLB_theorem_7_1_lower_bound

theorem solution :
    (open BilateralProfit in
      ∃ C c : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
        (∀ S : Fin T → ℝ × ℝ, (∀ t, S t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
            ∑ t, (profit (S t) (p, q) - expProfit (Kpin T) T S t) ≤
              C * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.log T ^ ((7 : ℝ) / 3)) ∧
        (∀ S : Fin T → ℝ × ℝ, (∀ t, S t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          ∀ ω : Fin T → Fin (Jpar (Kpin T)),
            (alg1Cost (Kpin T) T S ω : ℝ) ≤ C * (T : ℝ) ^ c)) ∧
    (open BilateralProfitMHR MeasureTheory BilateralProfit MechanismDesign.BilateralTrade in
      ∃ C : ℝ, 0 < C ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ π : (T : ℕ) → Policy T Ω, (∀ T, (π T).OneBit) ∧
          ∀ T : ℕ, 2 ≤ T → ∀ E : Environment, UnitSupport E → IsMHR E →
            ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
              (π T).regret P E.prior (p, q) ≤
                C * Real.sqrt T * Real.log T ^ ((5 : ℝ) / 2)) ∧
    (open BilateralProfitRegular MeasureTheory MechanismDesign.BilateralTrade in
      ∃ C : ℝ, 0 < C ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (π : (T : ℕ) → Policy T Ω),
          (∀ T, (π T).OneBit) ∧
          ∀ T : ℕ, 2 ≤ T → ∀ E : Environment, RegularUnit E →
            ∀ a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
              (π T).regret P E.prior a ≤ C * (T : ℝ) ^ ((3 : ℝ) / 5) * Real.log T ^ 5) ∧
    (open BilateralProfitLB MeasureTheory MechanismDesign.BilateralTrade in
      ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (π : Policy Ω),
          ∃ E : Environment, UnitSupport E ∧ E.Regular ∧
            ∃ a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
              c * (T : ℝ) ^ ((3 : ℝ) / 5) ≤ regret π P E.prior T a) :=
  ⟨BilateralProfit.theorem_4_1_regret_bound, BilateralProfitMHR.theorem_5_1_regret_bound,
    BilateralProfitRegular.theorem_6_1_regret_bound, BilateralProfitLB.theorem_7_1_lower_bound⟩
