-- Prove2me | solution 1 for Auto.distSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:11.663772+00:00
-- url     : https://prove2.me/submissions/1e1ccaf1-e13e-4c1a-be52-f30f86ca686b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_66.hex_3f.Thm_Auto_symForm_comm
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_18.hex_62.Thm_Auto_rowSum_eq_sum_symForm
public import Theorems.hex_b2.hex_43.Thm_Auto_sum_disjoint_pairs
public import Theorems.hex_cd.hex_60.Thm_Auto_distSum_eq_nested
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
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = (∑ i, rowSum f i x) ^ 2 - 4 * ∑ i, rowSum f i x ^ 2
      + 2 * ∑ i, ∑ j, symForm f i j x ^ 2 := by
  rw [distSum_eq_nested, sum_disjoint_pairs (fun i j ↦ symForm f i j x)
    (fun i j ↦ symForm_comm f i j x) (fun i ↦ symForm_self f i x)]
  simp only [rowSum_eq_sum_symForm]
end Auto
