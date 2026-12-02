-- Prove2me | solution 1 for UnitaryProducts.Paper.corrector_entry_solutions_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:04.332799+00:00
-- url     : https://prove2.me/submissions/96291fe2-2b0d-457f-9a85-cfff7174bb6c

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution (a : ℂ) (y : ℝ → ℂ)
    (hy : ∀ τ : ℝ, HasDerivAt y ((τ : ℂ) * a) τ) :
    (∀ τ : ℝ, y τ = y 0 + (τ : ℂ) ^ 2 / 2 * a) ∧ y (1 / 2) = y (-1 / 2) := by
  have hg : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ y t - (t : ℂ) * t / 2 * a) 0 τ := by
    intro τ
    have ht := hasDerivAt_ofReal τ
    refine ((hy τ).sub (((ht.mul ht).div_const 2).mul_const a)).congr_deriv ?_
    ring
  have hs : ∀ τ : ℝ, y τ = y 0 + (τ : ℂ) ^ 2 / 2 * a := by
    intro τ
    have h := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
      (fun t ↦ (hg t).deriv) τ 0
    simp only [ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero] at h
    linear_combination h
  refine ⟨hs, ?_⟩
  rw [hs, hs (-1 / 2), show (-1 / 2 : ℝ) = -(1 / 2) by ring, ofReal_neg, neg_sq]
end UnitaryProducts.Paper
