-- Prove2me | solution 1 for Auto.integral_sq_bigV_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:24.797454+00:00
-- url     : https://prove2.me/submissions/0f9f9add-9d83-470c-9213-86f1da0d453a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_99.hex_94.Thm_Auto_distSum_eq
public import Theorems.hex_97.hex_e3.Thm_Auto_integrable_distSum
public import Theorems.hex_8b.hex_7b.Thm_Auto_integral_distSum_eq_zero
public import Theorems.hex_44.hex_a1.Thm_Auto_integrable_sum_sq_rowSum
public import Theorems.hex_d8.hex_d3.Thm_Auto_integrable_sum_sq_symForm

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
    (hf : OrderedSuperorthogonal μ f) :
    ∫ x, bigV f x ^ 2 ∂μ ≤ 4 * ∫ x, ∑ i, rowSum f i x ^ 2 ∂μ := by
  have hD := integrable_distSum hf.memLp
  have hR := integrable_sum_sq_rowSum hf.memLp
  have hG := integrable_sum_sq_symForm hf.memLp
  have hkey : ∀ x : α, bigV f x ^ 2
      = distSum f x + 4 * (∑ i, rowSum f i x ^ 2) - 2 * ∑ i, ∑ j, symForm f i j x ^ 2 := by
    intro x
    rw [bigV, distSum_eq]
    ring
  have hGnn : 0 ≤ ∫ x, ∑ i, ∑ j, symForm f i j x ^ 2 ∂μ :=
    integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  calc ∫ x, bigV f x ^ 2 ∂μ
      = ∫ x, (distSum f x + 4 * (∑ i, rowSum f i x ^ 2)
          - 2 * ∑ i, ∑ j, symForm f i j x ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hkey)
    _ = (∫ x, distSum f x ∂μ) + 4 * (∫ x, ∑ i, rowSum f i x ^ 2 ∂μ)
          - 2 * ∫ x, ∑ i, ∑ j, symForm f i j x ^ 2 ∂μ := by
        have e0 : Integrable (fun x ↦ 4 * ∑ i, rowSum f i x ^ 2) μ := hR.const_mul 4
        have e1 : Integrable
            (fun x ↦ distSum f x + 4 * ∑ i, rowSum f i x ^ 2) μ := hD.add e0
        have e2 : Integrable (fun x ↦ 2 * ∑ i, ∑ j, symForm f i j x ^ 2) μ := hG.const_mul 2
        rw [integral_sub e1 e2, integral_add hD e0, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
    _ ≤ 4 * ∫ x, ∑ i, rowSum f i x ^ 2 ∂μ := by
        rw [integral_distSum_eq_zero hf]
        linarith
end Auto
