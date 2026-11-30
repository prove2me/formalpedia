-- Prove2me | solution 1 for Auto.sum_split_residues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:08:02.311726+00:00
-- url     : https://prove2.me/submissions/05efde99-9c42-43ff-9615-9d545417924e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_54.hex_cf.Thm_Auto_sum_residue_class

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N : ℕ} {β : Type*} [AddCommMonoid β] (F : ℕ → β) :
    (∑ j ∈ Finset.range N, F j)
      = ∑ r ∈ Finset.range 11, ∑ m ∈ Finset.range (classSize N r), F (r + 11 * m) := by
  have hmaps : ∀ j ∈ Finset.range N, j % 11 ∈ Finset.range 11 :=
    fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  exact Finset.sum_congr rfl fun r hr ↦ sum_residue_class (Finset.mem_range.mp hr) F
end Auto
