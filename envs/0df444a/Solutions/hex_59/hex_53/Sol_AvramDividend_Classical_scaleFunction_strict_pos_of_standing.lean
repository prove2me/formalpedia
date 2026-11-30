-- Prove2me | solution 1 for AvramDividend.Classical.scaleFunction_strict_pos_of_standing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T06:52:08.584801+00:00
-- url     : https://prove2.me/submissions/9e14ea97-a873-476b-8c18-d2738ce08031

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_ea.hex_68.Thm_AvramDividend_Classical_psi_eventually_positive_quadratic_of_gaussian
import Theorems.hex_e9.hex_a8.Thm_AvramDividend_Classical_psi_eventually_gt_of_boundedVariation
import Theorems.hex_01.hex_29.Thm_AvramDividend_Classical_psi_eventually_gt_of_infinite_small_jump_moment
import Theorems.hex_29.hex_ce.Thm_AvramDividend_Classical_psi_quadratic_upper
import Theorems.hex_79.hex_3f.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_eventual_psi_bound

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (a : ℝ) (ha : 0 < a) :
    0 < W a := by
  by_cases hσpos : 0 < X.σ
  · obtain ⟨β, C, hβ, hC, hboth⟩ :=
      psi_eventually_positive_quadratic_of_gaussian X q hσpos
    exact scaleFunction_strict_pos_of_eventual_psi_bound
      X q W hW β C hβ
      (fun θ hθ => (hboth θ hθ).1)
      (fun θ hθ => (hboth θ hθ).2) a ha
  · have hσzero : X.σ = 0 :=
      le_antisymm (le_of_not_gt hσpos) X.σ_nonneg
    have hψevent :
        ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ θ : ℝ, β₀ ≤ θ → q < X.ψ θ := by
      by_cases hBV : X.BoundedVariation
      · exact psi_eventually_gt_of_boundedVariation X hX hBV q hq
      · have hinf :
          (∫⁻ y in Ioo (-1 : ℝ) 0,
            ENNReal.ofReal |y| ∂X.ν) = ⊤ := by
          apply top_unique
          apply le_of_not_gt
          intro hfin
          exact hBV ⟨hσzero, hfin⟩
        exact psi_eventually_gt_of_infinite_small_jump_moment
          X hσzero hinf q hq
    obtain ⟨β₀, hβ₀, hψ⟩ := hψevent
    let β : ℝ := max 1 β₀
    let K : ℝ :=
      |X.c| + X.σ ^ 2 / 2 +
        ∫ y in Ioo (-1 : ℝ) 0, y ^ 2 ∂X.ν
    let C : ℝ := |K| + |q|
    have hβ : 0 ≤ β := by
      dsimp [β]
      linarith [le_max_left (1 : ℝ) β₀]
    have hβone : 1 ≤ β := by
      exact le_max_left _ _
    have hβ₀β : β₀ ≤ β := by
      exact le_max_right _ _
    have hψ' : ∀ θ : ℝ, β ≤ θ → q < X.ψ θ := by
      intro θ hθ
      exact hψ θ (le_trans hβ₀β hθ)
    have hquadratic : ∀ θ : ℝ, β ≤ θ →
        X.ψ θ - q ≤ C * (1 + θ ^ 2) := by
      intro θ hθ
      have hθone : 1 ≤ θ := le_trans hβone hθ
      have hup := psi_quadratic_upper X θ hθone
      have hK : X.ψ θ ≤ K * θ ^ 2 := by
        simpa only [K] using hup
      have hKabs : K ≤ |K| := le_abs_self K
      have hqabs : -q ≤ |q| := neg_le_abs q
      have hθsq : 0 ≤ θ ^ 2 := sq_nonneg θ
      have hKabs0 : 0 ≤ |K| := abs_nonneg K
      have hqabs0 : 0 ≤ |q| := abs_nonneg q
      have hKmul : K * θ ^ 2 ≤ |K| * θ ^ 2 :=
        mul_le_mul_of_nonneg_right hKabs hθsq
      have hqmul : 0 ≤ |q| * θ ^ 2 :=
        mul_nonneg hqabs0 hθsq
      dsimp [C]
      nlinarith
    exact scaleFunction_strict_pos_of_eventual_psi_bound
      X q W hW β C hβ hψ' hquadratic a ha
