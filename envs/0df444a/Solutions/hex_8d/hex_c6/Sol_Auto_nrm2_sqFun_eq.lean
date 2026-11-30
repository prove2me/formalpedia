-- Prove2me | solution 1 for Auto.nrm2_sqFun_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:11.920131+00:00
-- url     : https://prove2.me/submissions/8aae0148-67dd-4150-956b-9277365f08ca

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_50.hex_1b.Thm_Auto_pow4S_nonneg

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
    nrm2 μ (fun x ↦ sqFun f x ^ 2) = nrmS μ f ^ 2 := by
  have hp : (∫ x, (sqFun f x ^ 2) ^ 2 ∂μ) = pow4S μ f := by
    rw [pow4S]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [nrm2, hp, nrmS, ← Real.rpow_natCast (pow4S μ f ^ ((1:ℝ)/4)) 2,
    ← Real.rpow_mul (pow4S_nonneg _ _)]
  norm_num
end Auto
