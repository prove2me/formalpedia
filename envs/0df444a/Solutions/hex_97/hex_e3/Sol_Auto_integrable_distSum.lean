-- Prove2me | solution 1 for Auto.integrable_distSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:24:02.291361+00:00
-- url     : https://prove2.me/submissions/8f17143b-c55d-4c39-a54c-c54b7f8de9b3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_95.hex_d8.Thm_Auto_integrable_symForm_mul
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
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ distSum f x) μ :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ by
      by_cases h : Distinct4 i j k l
      · simpa only [if_pos h] using integrable_symForm_mul hf i j k l
      · simp only [if_neg h]
        exact integrable_zero α ℝ μ
end Auto
