-- Prove2me | solution 1 for NLabAdjunction.hom_equiv_to_unit_counit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:24:04.005828+00:00
-- url     : https://prove2.me/submissions/b4d789db-a14e-4408-a3f4-7b6af0654541

import Mathlib.CategoryTheory.Adjunction.Basic
open CategoryTheory

theorem solution.{u₁, v₁, u₂, v₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C) : Nonempty (Adjunction.CoreHomEquiv F G) → Nonempty (Adjunction.CoreUnitCounit F G) := by
  rintro ⟨h⟩
  let adj := Adjunction.mkOfHomEquiv h
  exact ⟨{ unit := adj.unit, counit := adj.counit
           left_triangle := by ext; simp
           right_triangle := by ext; simp }⟩
