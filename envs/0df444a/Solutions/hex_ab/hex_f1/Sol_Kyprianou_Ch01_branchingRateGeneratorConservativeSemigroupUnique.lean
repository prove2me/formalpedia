-- Prove2me | solution 1 for Kyprianou.Ch01.branchingRateGeneratorConservativeSemigroupUnique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T20:37:11.714832+00:00
-- url     : https://prove2.me/submissions/29ad453d-7bd4-4546-93d4-d24474d4f44e

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Theorems.hex_84.hex_c4.Thm_Kyprianou_Ch01_branchingSemigroupEqOfOneAncestor
import Theorems.hex_0b.hex_3b.Thm_Kyprianou_Ch01_branchingOneAncestorLawEqOfMatchingGenerator
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Uniqueness of the one-ancestor transition law implies uniqueness
of the entire conservative branching transition semigroup. -/
theorem solution
    (rate : ℝ≥0) (offspring : PMF ℕ)
    (hNoZeroJumps : offspring 1 = 0)
    (K₁ K₂ : PopulationLaws)
    (hBranch₁ : HasBranchingProperty K₁)
    (hBranch₂ : HasBranchingProperty K₂)
    (hSemi₁ : IsPopulationMarkovSemigroup K₁)
    (hSemi₂ : IsPopulationMarkovSemigroup K₂)
    (hInit₁ : ∀ y : ℕ, K₁ y 0 = PMF.pure y)
    (hInit₂ : ∀ y : ℕ, K₂ y 0 = PMF.pure y)
    (hGen₁ : IsBranchingRateGenerator K₁ rate offspring)
    (hGen₂ : IsBranchingRateGenerator K₂ rate offspring) :
    K₁ = K₂ := by
  have hOne : ∀ t : ℝ≥0, K₁ 1 t = K₂ 1 t :=
    Kyprianou.Ch01.branchingOneAncestorLawEqOfMatchingGenerator
      rate offspring hNoZeroJumps K₁ K₂
      hBranch₁ hBranch₂ hSemi₁ hSemi₂
      hInit₁ hInit₂ hGen₁ hGen₂
  exact Kyprianou.Ch01.branchingSemigroupEqOfOneAncestor
    K₁ K₂ hBranch₁ hBranch₂ hOne
