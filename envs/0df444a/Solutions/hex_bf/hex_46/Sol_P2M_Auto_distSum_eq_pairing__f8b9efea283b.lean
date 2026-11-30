-- Prove2me | solution 1 for P2M_Auto_distSum_eq_pairing__f8b9efea283b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:39.77956+00:00
-- url     : https://prove2.me/submissions/e2e6cd17-b1e4-4e18-9c95-cf00615206e3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_66.hex_3f.Thm_Auto_symForm_comm
public import Theorems.hex_d1.hex_3f.Thm_P2M_Auto_Distinct4_perm___2ccd7a4b80e2
public import Theorems.hex_78.hex_6d.Thm_P2M_Auto_sum__swap___31e4eecd68f3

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
    distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then symForm f i l x * symForm f j k x else 0 := by
  unfold distSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum₃_swap₁₃ fun j k l ↦
    if Distinct4 i j k l then symForm f i j x * symForm f k l x else 0]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : Distinct4 i j k l
  · rw [if_pos h.perm₂₄, if_pos h, symForm_comm f k j]
  · rw [if_neg fun hc ↦ h hc.perm₂₄, if_neg h]
end Auto
