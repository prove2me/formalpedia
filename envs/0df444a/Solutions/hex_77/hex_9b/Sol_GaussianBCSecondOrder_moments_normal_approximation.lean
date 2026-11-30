-- Prove2me | solution 1 for GaussianBCSecondOrder.moments_normal_approximation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T16:52:00.965851+00:00
-- url     : https://prove2.me/submissions/52b54fc6-6501-48b1-b35f-63bd436ee1e6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_13.hex_f3.Thm_GaussianBCSecondOrder_info_density_moments
import Theorems.hex_ab.hex_4a.Thm_GaussianBCSecondOrder_info_density_berry_esseen
import Theorems.hex_f2.hex_58.Thm_GaussianBCSecondOrder_info_density_bivariate_berry_esseen

open MeasureTheory ProbabilityTheory Filter Topology
open GaussianBCSecondOrder

theorem solution (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    (∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
        (∫ z, info₀ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₀ S₁ α ∧
          variance (info₀ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₀ S₁ α) ∧
        (∫ z, info₁ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₁ S₁ α ∧
          variance (info₁ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₁ S₁ α) ∧
        (∫ z, info₂ S₂ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₂ S₂ α ∧
          variance (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₂ S₂ α) ∧
        covariance (info₁ S₁ α u v) (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) =
          n * V₁₂ S₁ S₂ α ρ) ∧
    (∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t : ℝ,
        |(noiseLaw S₁ S₂ ρ n).real {z | info₀ S₁ α u v z ≤ t} -
            Phi ((t - n * C₀ S₁ α) / Real.sqrt (n * V₀ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
            Phi ((t - n * C₁ S₁ α) / Real.sqrt (n * V₁ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₂ S₂ α u v z ≤ t} -
            Phi ((t - n * C₂ S₂ α) / Real.sqrt (n * V₂ S₂ α))| ≤ B / Real.sqrt n) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Icc a b, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t₁ t₂ : ℝ,
          |(noiseLaw S₁ S₂ ρ n).real {z | t₁ < info₁ S₁ α u v z ∧ t₂ < info₂ S₂ α u v z} -
              Psi S₁ S₂ α ρ ((n * C₁ S₁ α - t₁) / Real.sqrt n)
                ((n * C₂ S₂ α - t₂) / Real.sqrt n)| ≤ B / Real.sqrt n) :=
  ⟨info_density_moments S₁ S₂ hS₂ hS, info_density_berry_esseen S₁ S₂ hS₂ hS,
    info_density_bivariate_berry_esseen S₁ S₂ hS₂ hS⟩
