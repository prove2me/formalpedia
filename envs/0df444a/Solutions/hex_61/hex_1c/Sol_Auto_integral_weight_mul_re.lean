-- Prove2me | solution 1 for Auto.integral_weight_mul_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:39:43.277143+00:00
-- url     : https://prove2.me/submissions/848f4ab7-3128-4673-ba6b-b61e1e157aea

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_5a.hex_96.Thm_Auto_intervalIntegral_re
public import Theorems.hex_bc.hex_29.Thm_Auto_continuous_absKernel_mul_eZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution (N : ℕ) (k : ℤ) (z : ℂ) :
    (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * (eZ k θ * z).re)
      = (kernelMoment N k * z).re := by
  have h1 : ∀ θ : ℝ, |hilbertKernel N θ| * (eZ k θ * z).re
      = (((|hilbertKernel N θ| : ℝ) : ℂ) * eZ k θ * z).re := by
    intro θ
    rw [mul_assoc, ← Complex.re_ofReal_mul]
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ ((|hilbertKernel N θ| : ℝ) : ℂ) * eZ k θ * z) volume 0 1 :=
    ((continuous_absKernel_mul_eZ N k).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral_re hint,
    intervalIntegral.integral_mul_const, kernelMoment]
end Auto
