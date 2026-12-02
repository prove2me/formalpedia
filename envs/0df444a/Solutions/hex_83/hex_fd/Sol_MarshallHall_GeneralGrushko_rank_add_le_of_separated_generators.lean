-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_add_le_of_separated_generators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:36.468429+00:00
-- url     : https://prove2.me/submissions/381cb2f7-8d1b-4af8-9f6c-e958df33a6d6

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_10.hex_8f.Thm_MarshallHall_GeneralGrushko_separated_left_closure
import Theorems.hex_3b.hex_40.Thm_MarshallHall_GeneralGrushko_separated_right_closure
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (s : Fin n → Sum G H)
    [Group.FG G] [Group.FG H]
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Group.rank G + Group.rank H ≤ n := by
  classical
  let A : Finset G := leftGenerators s
  let B : Finset H := rightGenerators s
  have hA : Subgroup.closure (A : Set G) = ⊤ := by
    simpa [A] using separated_left_closure s hs
  have hB : Subgroup.closure (B : Set H) = ⊤ := by
    simpa [B] using separated_right_closure s hs
  have hrank : Group.rank G + Group.rank H ≤ A.card + B.card :=
    Nat.add_le_add (Group.rank_le hA) (Group.rank_le hB)
  have hcardA : A.card ≤ Fintype.card (leftIndex s) := by
    dsimp [A]
    exact Finset.card_image_le
  have hcardB : B.card ≤ Fintype.card (rightIndex s) := by
    dsimp [B]
    exact Finset.card_image_le
  have hindices : Fintype.card (leftIndex s) + Fintype.card (rightIndex s) = n := by
    let p : Fin n → Prop := fun i => ∃ g : G, s i = Sum.inl g
    have hcomp := @Fintype.card_subtype_compl (Fin n) inferInstance p
      (leftIndexFintype s) (rightIndexFintype s)
    have hle := @Fintype.card_subtype_le (Fin n) inferInstance p (leftIndexFintype s)
    have hcomp' : Fintype.card (rightIndex s) = Fintype.card (Fin n) -
        Fintype.card (leftIndex s) := by
      simpa [leftIndex, rightIndex, p] using hcomp
    have hle' : Fintype.card (leftIndex s) ≤ Fintype.card (Fin n) := by
      simpa [leftIndex, p] using hle
    calc
      Fintype.card (leftIndex s) + Fintype.card (rightIndex s) =
          Fintype.card (leftIndex s) +
            (Fintype.card (Fin n) - Fintype.card (leftIndex s)) := by rw [hcomp']
      _ = Fintype.card (Fin n) := Nat.add_sub_of_le hle'
      _ = n := Fintype.card_fin n
  exact hrank.trans ((Nat.add_le_add hcardA hcardB).trans_eq hindices)
end MarshallHall.GeneralGrushko
