-- Prove2me | solution 1 for Auto.sign_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:20.138116+00:00
-- url     : https://prove2.me/submissions/9019b507-10b0-4259-83d3-a2d1b66f1b14

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (i j : Fin N) :
    ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 = if i = j then 0 else 1 := by
  rcases eq_or_ne i j with h | h
  · subst h; simp
  · have hne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by
      have : (i : ℕ) ≠ (j : ℕ) := fun hc ↦ h (Fin.ext hc)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, if_neg h]; norm_num
    · rw [Int.sign_eq_one_of_pos hgt, if_neg h]; norm_num
end Auto
