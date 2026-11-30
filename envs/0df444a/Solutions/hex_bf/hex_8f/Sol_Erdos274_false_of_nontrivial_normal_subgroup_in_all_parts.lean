-- Prove2me | solution 1 for Erdos274.false_of_nontrivial_normal_subgroup_in_all_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:22.612112+00:00
-- url     : https://prove2.me/submissions/142ce567-2f3a-4f43-b81b-0f669dc91f12

module
public import Definitions.hex_b3.hex_39.Def_Erdos274_Statements
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Theorems.hex_57.hex_0e.Thm_Erdos274_Group_ExactCovering_quotient_part_index


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u v
namespace Erdos274
theorem _root_.solution
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {ι : Type v} [Fintype ι]
    (C : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι)
    (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G))
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hfull : ∀ i, N ≤ C.parts i) :
  False := by
  classical
  have hNcard : 1 < Nat.card N := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  have hqcard : Nat.card (G ⧸ N) < Nat.card G := by
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hqpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    rw [hcard]
    calc Nat.card (G ⧸ N) = Nat.card (G ⧸ N) * 1 := (Nat.mul_one _).symm
      _ < Nat.card (G ⧸ N) * Nat.card N :=
        Nat.mul_lt_mul_of_pos_left hNcard hqpos
  let C' := C.quotient N hfull
  obtain ⟨i, j, hij, hidx⟩ := hmin (G ⧸ N) hqcard ι C' hι
  exact hij (hinj (by
    have hi := C.quotient_part_index N hfull i
    have hj := C.quotient_part_index N hfull j
    simpa only [C'] using hi.symm.trans (hidx.trans hj)))
end Erdos274
