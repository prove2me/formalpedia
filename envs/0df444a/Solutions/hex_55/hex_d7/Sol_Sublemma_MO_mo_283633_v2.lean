-- Prove2me | solution 1 for Sublemma.MO.mo_283633_v2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:07:58.587987+00:00
-- url     : https://prove2.me/submissions/73446a20-4061-4e88-ad5d-4b6504bf185e

import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Definitions.hex_79.hex_73.Def_Sublemma_Defs_mo_283633

set_option autoImplicit false

open Sublemma.Defs.mo_283633
open CategoryTheory CategoryTheory.Limits
universe u

/-- The identity bimonad on `Type u`. -/
def idBimonad : Bimonad (Type u) where
  toMonad := Monad.id (Type u)
  ε := 𝟙 _
  δ := 𝟙 _
  distributive := 𝟙 _
  distributive_unit := fun _ => rfl
  distributive_counit := fun _ => rfl
  distributive_mul := fun _ => rfl
  distributive_comul := fun _ => rfl
  unit_counit := fun _ => rfl
  mul_counit := fun _ => rfl
  unit_comul := fun _ => rfl
  mul_comul := fun _ => rfl

theorem solution : ∃ B : Bimonad (Type u),
    PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) := by
  refine ⟨idBimonad, ?_, ?_, ?_, ?_⟩
  · show PreservesFiniteLimits (𝟭 (Type u))
    infer_instance
  · show PreservesFiniteColimits (𝟭 (Type u))
    infer_instance
  · show PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj (𝟭 (Type u)))
    infer_instance
  · show PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj (𝟭 (Type u)))
    infer_instance

