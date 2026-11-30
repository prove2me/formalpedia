-- Prove2me | solution 1 for Auto.integral_sqFun_sq_mul_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:46:51.173884+00:00
-- url     : https://prove2.me/submissions/0a5aac20-5423-4225-8b12-ac2d08440dc1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_8b.hex_d5.Thm_Auto_integrable_bilinIntegrand
public import Theorems.hex_1a.hex_70.Thm_Auto_sqFun_sq_mul_re_eq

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
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (w : ℂ) (n n' : Fin N) :
    (∫ x, sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re ∂μ)
      = (w * bilinC μ f n n').re := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sqFun_sq_mul_re_eq f w n n' x),
    show (∫ x, (w * ∑ m, f m x * f n x * conj (f m x * f n' x)).re ∂μ)
        = (∫ x, w * ∑ m, f m x * f n x * conj (f m x * f n' x) ∂μ).re from
      _root_.integral_re ((integrable_bilinIntegrand hf n n').const_mul w),
    MeasureTheory.integral_const_mul, bilinC]
end Auto
