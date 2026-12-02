-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:40.217154+00:00
-- url     : https://prove2.me/submissions/8a749cbc-6679-4119-b695-ac6dfc9ea42a

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_75.hex_e9.Thm_MarshallHall_GeneralGrushko_nielsenStep_closure_eq

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    {x y : Fin n → A} (h : NielsenEquivalent x y) :
    Subgroup.closure (Set.range x) = Subgroup.closure (Set.range y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => rfl
  | single h => exact nielsenStep_closure_eq h
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
end MarshallHall.GeneralGrushko
