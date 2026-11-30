-- Prove2me | solution 1 for DensityHalesJewett.Subspace.dens_inter_range_eq_relativeDensity_mul_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:59.141892+00:00
-- url     : https://prove2.me/submissions/ce2ce615-c66f-46cb-bbe4-57d5842216dd

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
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
namespace Subspace
theorem _root_.solution
    {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)]
    (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) =
      (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by
  classical
  let B := Finset.univ.filter fun x : η → α ↦ W x ∈ A
  have hAB : A ∩ range W = B.image W := by
    ext w
    simp only [B, range, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    grind
  rw [hAB]
  simp only [Finset.nnratCast_dens, relativeDensity, range, B]
  rw [Finset.card_image_iff.mpr (Subspace.injective W).injOn,
    Finset.card_image_iff.mpr (Subspace.injective W).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hB : (Finset.univ.filter fun x : η → α ↦ W x ∈ A) = ∅ :=
      Subsingleton.elim _ _
    rw [hB]
    simp
  · field_simp
    simp only [Finset.card_univ]
end Subspace
end DensityHalesJewett
