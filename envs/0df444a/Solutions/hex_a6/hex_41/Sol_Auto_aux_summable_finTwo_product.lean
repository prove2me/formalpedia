-- Prove2me | solution 1 for Auto.aux_summable_finTwo_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:20:09.049912+00:00
-- url     : https://prove2.me/submissions/05437907-c8dc-48cf-8379-8481d4554433

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {f₀ f₁ : ℕ → ℝ}
    (h₀nonneg : ∀ a, 0 ≤ f₀ a) (h₁nonneg : ∀ a, 0 ≤ f₁ a)
    (h₀ : Summable f₀) (h₁ : Summable f₁) :
    Summable (fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1)) := by
  refine (aux_finTwoNatEquivProd.symm.summable_iff
    (f := fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1))).mp ?_
  change Summable (fun p : ℕ × ℕ => f₀ p.1 * f₁ p.2)
  refine (summable_prod_of_nonneg ?_).2 ?_
  · rintro ⟨a, b⟩
    exact mul_nonneg (h₀nonneg a) (h₁nonneg b)
  constructor
  · intro a
    simpa using h₁.mul_left (f₀ a)
  · simpa only [tsum_mul_left] using h₀.mul_right (∑' b, f₁ b)
end Auto
