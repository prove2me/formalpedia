-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenStep_closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:04.531209+00:00
-- url     : https://prove2.me/submissions/1962b098-af9a-4886-9233-34b78ce6444c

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
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    {x y : Fin n → A} (h : NielsenStep x y) :
    Subgroup.closure (Set.range x) = Subgroup.closure (Set.range y) := by
  cases h with
  | perm e h =>
      subst y
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨i, rfl⟩
        refine Subgroup.subset_closure ⟨e.symm i, ?_⟩
        simp [Function.comp_apply]
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨i, rfl⟩
        refine Subgroup.subset_closure ⟨e i, ?_⟩
        simp [Function.comp_apply]
  | invert i h =>
      subst y
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨k, rfl⟩
        by_cases hki : k = i
        · subst k
          have hi : x i ∈ Subgroup.closure
              (Set.range (Function.update x i (x i)⁻¹)) := by
            have hi' : (x i)⁻¹ ∈ Subgroup.closure
                (Set.range (Function.update x i (x i)⁻¹)) :=
              Subgroup.subset_closure ⟨i, by simp⟩
            simpa using (Subgroup.inv_mem _ hi')
          exact hi
        · have hk : Function.update x i (x i)⁻¹ k = x k := by
            simp [hki]
          rw [← hk]
          exact Subgroup.subset_closure ⟨k, rfl⟩
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨k, rfl⟩
        by_cases hki : k = i
        · subst k
          have hi : x i ∈ Subgroup.closure (Set.range x) :=
            Subgroup.subset_closure ⟨i, rfl⟩
          simpa using (Subgroup.inv_mem _ hi)
        · have hk : Function.update x i (x i)⁻¹ k = x k := by
            simp [hki]
          rw [hk]
          exact Subgroup.subset_closure ⟨k, rfl⟩
  | mulRight i j hij h =>
      subst y
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨k, rfl⟩
        by_cases hki : k = i
        · subst k
          have hi : x i * x j ∈ Subgroup.closure
              (Set.range (Function.update x i (x i * x j))) :=
            Subgroup.subset_closure ⟨i, by simp⟩
          have hj : x j ∈ Subgroup.closure
              (Set.range (Function.update x i (x i * x j))) := by
            apply Subgroup.subset_closure
            exact ⟨j, by simp [hij.symm]⟩
          simpa [mul_assoc] using
            (Subgroup.mul_mem _ hi (Subgroup.inv_mem _ hj))
        · have hk : Function.update x i (x i * x j) k = x k := by
            simp [hki]
          rw [← hk]
          exact Subgroup.subset_closure ⟨k, rfl⟩
      · apply (Subgroup.closure_le _).mpr
        rintro z ⟨k, rfl⟩
        by_cases hki : k = i
        · subst k
          have hi : x i ∈ Subgroup.closure (Set.range x) :=
            Subgroup.subset_closure ⟨i, rfl⟩
          have hj : x j ∈ Subgroup.closure (Set.range x) :=
            Subgroup.subset_closure ⟨j, rfl⟩
          simpa using Subgroup.mul_mem _ hi hj
        · have hk : Function.update x i (x i * x j) k = x k := by
            simp [hki]
          rw [hk]
          exact Subgroup.subset_closure ⟨k, rfl⟩
end MarshallHall.GeneralGrushko
