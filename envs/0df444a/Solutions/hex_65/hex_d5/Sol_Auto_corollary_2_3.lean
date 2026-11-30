-- Prove2me | solution 1 for Auto.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:16:04.51713+00:00
-- url     : https://prove2.me/submissions/2c23721c-b801-414f-b6b7-14004d680a2c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_ab.hex_45.Thm_Auto_sq_rowSum_le
public import Theorems.hex_44.hex_a1.Thm_Auto_integrable_sum_sq_rowSum
public import Theorems.hex_75.hex_9f.Thm_Auto_integral_sq_bigV_le
public import Theorems.hex_94.hex_38.Thm_Auto_integrable_normSq_mul_normSq_signedSum
public import Theorems.hex_20.hex_4c.Thm_Auto_integral_normSq_mul_normSq_signedSum_le
public import Theorems.hex_0a.hex_f2.Thm_Auto_sum_integral_normSq_mul_normSq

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
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) :
    ∫ x, bigV f x ^ 2 ∂μ ≤ 4 * pow4S μ f := by
  have hRow := integrable_sum_sq_rowSum hf.memLp
  have hWsum : Integrable (fun x ↦ ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2) μ :=
    integrable_finsetSum _ fun m _ ↦ integrable_normSq_mul_normSq_signedSum hf.memLp m
  have step1 : (∫ x, ∑ m, rowSum f m x ^ 2 ∂μ)
      ≤ ∫ x, ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2 ∂μ :=
    integral_mono hRow hWsum fun x ↦ Finset.sum_le_sum fun m _ ↦ sq_rowSum_le f m x
  have step2 : (∫ x, ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2 ∂μ) ≤ pow4S μ f := by
    rw [integral_finsetSum _ (fun m _ ↦ integrable_normSq_mul_normSq_signedSum hf.memLp m),
      ← sum_integral_normSq_mul_normSq hf.memLp]
    exact Finset.sum_le_sum fun m _ ↦
      integral_normSq_mul_normSq_signedSum_le hf.memLp h29 m
  calc ∫ x, bigV f x ^ 2 ∂μ
      ≤ 4 * ∫ x, ∑ m, rowSum f m x ^ 2 ∂μ := integral_sq_bigV_le hf
    _ ≤ 4 * pow4S μ f := by linarith
end Auto
