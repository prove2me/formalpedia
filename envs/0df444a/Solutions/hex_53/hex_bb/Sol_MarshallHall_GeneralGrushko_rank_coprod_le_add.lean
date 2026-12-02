-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_coprod_le_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:58.479896+00:00
-- url     : https://prove2.me/submissions/377995a8-2e5a-4b23-963b-0ab7e41c6fa5

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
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
theorem _root_.solution [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) ≤ Group.rank G + Group.rank H := by
  classical
  obtain ⟨S, hScard, hS⟩ := Group.rank_spec G
  obtain ⟨T, hTcard, hT⟩ := Group.rank_spec H
  let U : Finset (G ∗ H) := S.image inl ∪ T.image inr
  have hU : Subgroup.closure (U : Set (G ∗ H)) = ⊤ := by
    dsimp [U]
    rw [Finset.coe_union]
    rw [Subgroup.closure_union]
    rw [Finset.coe_image, Finset.coe_image]
    have hleftfin : Subgroup.closure ((inl : G →* G ∗ H) '' (S : Set G)) =
        MonoidHom.range (inl : G →* G ∗ H) := by
      rw [← MonoidHom.map_closure, hS, ← MonoidHom.range_eq_map]
    have hrightfin : Subgroup.closure ((inr : H →* G ∗ H) '' (T : Set H)) =
        MonoidHom.range (inr : H →* G ∗ H) := by
      rw [← MonoidHom.map_closure, hT, ← MonoidHom.range_eq_map]
    rw [hleftfin, hrightfin, range_inl_sup_range_inr]
  refine (Group.rank_le (S := U) hU).trans ?_
  change (S.image inl ∪ T.image inr).card ≤ _
  calc
    (S.image inl ∪ T.image inr).card ≤ (S.image inl).card + (T.image inr).card :=
      Finset.card_union_le (S.image inl) (T.image inr)
    _ = Group.rank G + Group.rank H := by
      rw [Finset.card_image_of_injective _ inl_injective,
        Finset.card_image_of_injective _ inr_injective, hScard, hTcard]
end MarshallHall.GeneralGrushko
