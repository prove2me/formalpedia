-- Prove2me | solution 1 for Auto.integral_distSum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:50.778724+00:00
-- url     : https://prove2.me/submissions/cef8eb7f-f3ca-4f17-82d9-ca6bf21499e9

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_c1.hex_ee.Thm_Auto_three_mul_distSum
public import Theorems.hex_8d.hex_e6.Thm_Auto_integral_pairingSum_eq_zero
public import Theorems.hex_3f.hex_71.Thm_Auto_integrable_pairingSum
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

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
    (hf : OrderedSuperorthogonal μ f) : ∫ x, distSum f x ∂μ = 0 := by
  have key : (3 : ℝ) * ∫ x, distSum f x ∂μ = 0 := by
    rw [← MeasureTheory.integral_const_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ three_mul_distSum f x)]
    have hint : ∀ i j k l : Fin N,
        Integrable (fun x ↦ if Distinct4 i j k l then pairingSum f i j k l x else 0) μ := by
      intro i j k l
      by_cases h : Distinct4 i j k l
      · simpa only [if_pos h] using integrable_pairingSum hf.memLp i j k l
      · simp only [if_neg h]
        exact integrable_zero α ℝ μ
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h : Distinct4 i j k l
    · rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ if_pos h)]
      exact integral_pairingSum_eq_zero hf h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2
    · rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ if_neg h),
        MeasureTheory.integral_zero]
  linarith
end Auto
