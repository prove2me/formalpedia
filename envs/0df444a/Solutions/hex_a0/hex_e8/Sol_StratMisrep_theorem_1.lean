-- Prove2me | solution 1 for StratMisrep.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:29.490472+00:00
-- url     : https://prove2.me/submissions/a3bd8466-1cfa-4a2a-8fda-8c528ba02d25

import Theorems.hex_ef.hex_55.Thm_StratMisrep_optimal_exists
import Theorems.hex_f3.hex_21.Thm_StratMisrep_theorem_1_structure

open StratMisrep

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ Q U : ℝ → ℝ, IsOptimal D η α n k Q U) ∧
      ∀ Q U : ℝ → ℝ, IsOptimal D η α n k Q U →
        ∃ I : Set (ℝ × ℝ), I.Countable ∧
          (∀ p ∈ I, D.lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.hi) ∧
          (∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo p'.1 p'.2)) ∧
          (∀ p ∈ I, ExactlyOneRegion D η n k Q U p.1 p.2) ∧
          ∀ θ ∈ Set.Icc D.lo D.hi,
            (∃ p ∈ I, θ ∈ Set.Ioo p.1 p.2) ∨ (∃ p ∈ I, θ = p.1 ∨ θ = p.2) ∨
              (Q θ = U θ ∧ U θ = QE D n k θ ∧
                ¬ ∃ a b : ℝ, D.lo ≤ a ∧ a < θ ∧ θ < b ∧ b ≤ D.hi ∧
                  (NoTension D η n k Q U a b ∨ NoEffort D η n k Q U a b ∨
                    Efficient D η n k Q U a b)) :=
  ⟨optimal_exists D n k η α hk hkn hη hα,
    fun Q U hopt => theorem_1_structure D n k η α hk hkn hη hα Q U hopt⟩
