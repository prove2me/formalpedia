-- Prove2me | solution 1 for DensityHalesJewett.firstFailurePiece_disjoint_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:26.886615+00:00
-- url     : https://prove2.me/submissions/f7d843d5-b60c-4297-bd2d-43381410e791

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) {i j : Fin k} (hij : i < j) :
    Disjoint (firstFailurePiece C i : Set X) (firstFailurePiece C j : Set X) := by
  dsimp only [Disjoint]
  intro x hxi hxj
  simp only [firstFailurePiece, coe_inter, coe_compl, coe_filter, mem_univ, true_and,
    Set.subset_inter_iff] at *
  simp only [Set.bot_eq_empty, Set.subset_empty_iff]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  exact (hxi.1 hy) (hxj.2 hy i hij)
end DensityHalesJewett
