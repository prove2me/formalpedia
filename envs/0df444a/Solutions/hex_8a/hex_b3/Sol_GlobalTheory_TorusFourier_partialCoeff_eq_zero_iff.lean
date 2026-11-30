-- Prove2me | solution 1 for GlobalTheory.TorusFourier.partialCoeff_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:47:01.894277+00:00
-- url     : https://prove2.me/submissions/0cebeaac-d389-45f4-acd4-9ccaf616127f

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_9d.hex_51.Thm_GlobalTheory_TorusFourier_exists_bound
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_TorusFourier_eq_zero_iff
import Theorems.hex_16.hex_72.Thm_GlobalTheory_TorusFourier_continuous_partialCoeff
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_TorusFourier_partialCoeff_add_period
import Theorems.hex_e7.hex_05.Thm_GlobalTheory_TorusFourier_coeff_partialCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x)
    {ν : W₁ →ₗ[ℝ] ℝ} (hν : ∀ l ∈ L₁, ∃ k : ℤ, ν l = k) :
    partialCoeff μ₁ D₁ j f ν = 0 ↔
      ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → χ ∘ₗ j = ν → coeff μ D f χ = 0 := by
  obtain ⟨C, hC⟩ := exists_bound L hc hf
  rw [eq_zero_iff L hD (continuous_partialCoeff h1 j hc hC ν)
    fun l hl x => partialCoeff_add_period D₁ j ν (hf l hl) x]
  refine forall_congr' fun χ => forall_congr' fun hχ => ?_
  rw [coeff_partialCoeff L hD hD₁ h0 h1 j hc hf hf₁ hν hχ]
  by_cases h : χ ∘ₗ j = ν <;> simp [h]
end GlobalTheory.TorusFourier
