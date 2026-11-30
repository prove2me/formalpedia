-- Prove2me | solution 1 for PeterfalviProblem.Paley.card_paleySet_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:21.625795+00:00
-- url     : https://prove2.me/submissions/e4aebc22-5e9b-46eb-8931-b015a94fdfeb

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_3b.hex_fe.Thm_PeterfalviProblem_Paley_sub_inv_sq_mem_paleySet
import Theorems.hex_60.hex_d4.Thm_PeterfalviProblem_Paley_eq_or_of_sub_inv_sq_eq

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
namespace PeterfalviProblem.Paley
theorem _root_.solution [Fintype F] (h30 : (3 : F) = 0) (hnegsq : ¬ IsSquare (-1 : F))
    (T : Finset F) (hT : ∀ a, a ∈ T ↔ a ∈ paleySet F) : Fintype.card F - 3 ≤ 4 * #T := by
  classical
  have hchar2 : (2 : F) ≠ 0 := fun h2 => hnegsq ⟨1, by linear_combination -h2⟩
  set g : Fˣ → F := fun u => ((u : F) - (u : F)⁻¹) ^ 2 with hg
  set D : Finset Fˣ := {u ∈ univ | u ^ 2 ≠ 1} with hD
  -- the units with `u² = 1` are `±1`, so the domain has `|F| - 3` elements
  have hsq1 : ∀ u : Fˣ, u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
    intro u
    constructor
    · intro hu
      have hval : (u : F) ^ 2 = 1 := by
        have := congrArg (Units.val (α := F)) hu
        simpa using this
      have hfac : ((u : F) - 1) * ((u : F) + 1) = 0 := by linear_combination hval
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (Units.ext (by push_cast; linear_combination h1))
      · exact Or.inr (Units.ext (by push_cast; linear_combination h1))
    · rintro (rfl | rfl) <;> simp
  have hne11 : (1 : Fˣ) ≠ -1 := by
    intro h
    refine hchar2 ?_
    have := congrArg (Units.val (α := F)) h
    push_cast at this
    linear_combination this
  have hDcard : #D = Fintype.card F - 3 := by
    have hsplit : #{u ∈ (univ : Finset Fˣ) | u ^ 2 ≠ 1} + #{u ∈ (univ : Finset Fˣ) | ¬ u ^ 2 ≠ 1}
        = #(univ : Finset Fˣ) :=
      Finset.card_filter_add_card_filter_not (s := (univ : Finset Fˣ)) _
    have hneg : #{u ∈ (univ : Finset Fˣ) | ¬ u ^ 2 ≠ 1} = 2 := by
      have hset : {u ∈ (univ : Finset Fˣ) | ¬ u ^ 2 ≠ 1} = ({1, -1} : Finset Fˣ) := by
        ext u
        simp [hsq1 u]
      rw [hset, Finset.card_insert_of_notMem (by simpa using hne11), Finset.card_singleton]
    have hunits : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Finset.card_univ] at hsplit
    rw [hD]
    omega
  -- the image lands in `T`, with fibres of size at most four
  have himage : D.image g ⊆ T := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have hu2 : u ^ 2 ≠ 1 := by simpa [hD] using hu
    exact (hT _).mpr (sub_inv_sq_mem_paleySet h30 hnegsq hu2)
  have hfibre : ∀ b ∈ D.image g, #{u ∈ D | g u = b} ≤ 4 := by
    intro b hb
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
    refine le_trans (Finset.card_le_card (t := ({w, -w, w⁻¹, -w⁻¹} : Finset Fˣ)) ?_) ?_
    · intro u hu
      have := eq_or_of_sub_inv_sq_eq (F := F) (Finset.mem_filter.mp hu).2
      simpa using this
    · refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      exact le_trans (Finset.card_insert_le _ _) (by simp)
  calc Fintype.card F - 3 = #D := hDcard.symm
    _ ≤ 4 * #(D.image g) := Finset.card_le_mul_card_image _ _ hfibre
    _ ≤ 4 * #T := Nat.mul_le_mul_left _ (Finset.card_le_card himage)
end PeterfalviProblem.Paley
