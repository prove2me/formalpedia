-- Prove2me | solution 1 for Auto.sum_residue_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:02:10.709547+00:00
-- url     : https://prove2.me/submissions/0a895b17-a45c-4fc7-b648-d1944e156021

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N r : ℕ} (_hr : r < 11) {β : Type*} [AddCommMonoid β]
    (F : ℕ → β) :
    (∑ j ∈ (Finset.range N).filter (fun j ↦ j % 11 = r), F j)
      = ∑ m ∈ Finset.range (classSize N r), F (r + 11 * m) := by
  refine Finset.sum_nbij' (i := fun j ↦ j / 11) (j := fun m ↦ r + 11 * m) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_range, classSize]
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    rw [classSize] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    omega
  · intro m hm
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    congr 1
    omega
end Auto
