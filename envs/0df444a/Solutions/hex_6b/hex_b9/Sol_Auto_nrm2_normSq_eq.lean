-- Prove2me | solution 1 for Auto.nrm2_normSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:09.69+00:00
-- url     : https://prove2.me/submissions/39332d0f-31c9-4094-9150-5da02832d82b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_56.hex_1b.Thm_Auto_pow4_nonneg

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) :
    nrm2 μ (fun x ↦ ‖∑ n, f n x‖ ^ 2) = nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2 := by
  have hp : (∫ x, (‖∑ n, f n x‖ ^ 2) ^ 2 ∂μ) = pow4 μ (fun x ↦ ∑ n, f n x) := by
    rw [pow4]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [nrm2, hp, nrm4, ← Real.rpow_natCast (pow4 μ (fun x ↦ ∑ n, f n x) ^ ((1:ℝ)/4)) 2,
    ← Real.rpow_mul (pow4_nonneg _ _)]
  norm_num
end Auto
