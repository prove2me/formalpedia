-- Prove2me | solution 1 for Auto.sum_sum_symForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:19:38.007225+00:00
-- url     : https://prove2.me/submissions/dec03fed-9aa9-46c2-ab9e-d9f0a472bd1b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_18.hex_62.Thm_Auto_rowSum_eq_sum_symForm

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
    ∑ i, ∑ j, symForm f i j x = ∑ i, rowSum f i x := by
  exact (Finset.sum_congr rfl fun i _ ↦ (rowSum_eq_sum_symForm f i x)).symm
end Auto
