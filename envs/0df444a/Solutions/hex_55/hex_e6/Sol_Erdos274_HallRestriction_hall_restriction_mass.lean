-- Prove2me | solution 1 for Erdos274.HallRestriction.hall_restriction_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:39.327538+00:00
-- url     : https://prove2.me/submissions/ed85425a-c61e-4f12-9763-b77dc6ab1918

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_5e.hex_93.Thm_Erdos274_HallRestriction_fiberPart_index
public import Theorems.hex_cd.hex_57.Thm_Erdos274_HallRestriction_mem_fiberIndex_of_relIndex_eq_index
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_ed.hex_8b.Thm_Erdos274_fiberCover_sum_inv_index
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]
open Classical
namespace Erdos274.HallRestriction
theorem _root_.solution [Finite G] (P : Group.ExactCovering G ι)
    (K : Subgroup G) (x : G) (J : Finset ι)
    (hJ : ∀ j ∈ J, (P.parts j).relIndex K = (P.parts j).index) :
    ∑ i ∈ (Finset.univ.filter fun i ↦
        ((P.reps i • (P.parts i : Set G)) ∩ (x • (K : Set G))).Nonempty) \ J,
          ((P.parts i).relIndex K : ℚ)⁻¹
      = 1 - ∑ j ∈ J, ((P.parts j).index : ℚ)⁻¹ := by
  classical
  set p : ι → Prop := fun i ↦
    ((P.reps i • (P.parts i : Set G)) ∩ (x • (K : Set G))).Nonempty with hp
  have hactive : ∑ i ∈ Finset.univ.filter p, ((P.parts i).relIndex K : ℚ)⁻¹ = 1 := by
    have hmem : ∀ i : ι, i ∈ Finset.univ.filter p ↔ p i := fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : ∑ i ∈ Finset.univ.filter p, ((P.parts i).relIndex K : ℚ)⁻¹
        = ∑ i : P.FiberIndex K x, ((P.parts i.1).relIndex K : ℚ)⁻¹ :=
      Finset.sum_subtype _ hmem _
    rw [hsub, ← fiberCover_sum_inv_index P K x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fiberPart_index]
  have hJsub : J ⊆ Finset.univ.filter p := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_fiberIndex_of_relIndex_eq_index P (hJ j hj) x⟩
  have hsplit := Finset.sum_sdiff (f := fun i ↦ ((P.parts i).relIndex K : ℚ)⁻¹) hJsub
  have hJsum : ∑ j ∈ J, ((P.parts j).relIndex K : ℚ)⁻¹
      = ∑ j ∈ J, ((P.parts j).index : ℚ)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hJ j hj]
  rw [hactive] at hsplit
  rw [← hsplit, hJsum]
  ring
end Erdos274.HallRestriction
