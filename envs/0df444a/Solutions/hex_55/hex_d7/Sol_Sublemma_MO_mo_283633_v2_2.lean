-- Prove2me | solution 2 for Sublemma.MO.mo_283633_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T21:20:57.608112+00:00
-- url     : https://prove2.me/submissions/ae0ffd25-3f60-4961-8506-91d7ea7df9b6

import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Definitions.hex_79.hex_73.Def_Sublemma_Defs_mo_283633

set_option autoImplicit false

open Sublemma.Defs.mo_283633
open CategoryTheory CategoryTheory.Limits
universe u

private abbrev idB : Bimonad (Type u) where
  toFunctor := 𝟭 _
  η := 𝟙 _
  μ := 𝟙 _
  ε := 𝟙 _
  δ := 𝟙 _
  distributive := 𝟙 _
  distributive_unit := by intro X; rfl
  distributive_counit := by intro X; rfl
  distributive_mul := by intro X; rfl
  distributive_comul := by intro X; rfl
  unit_counit := by intro X; rfl
  mul_counit := by intro X; rfl
  unit_comul := by intro X; rfl
  mul_comul := by intro X; rfl

theorem solution : ∃ B : Bimonad (Type u),
    PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) := by
  refine ⟨idB, ?_, ?_, ?_, ?_⟩
  · exact (inferInstance : PreservesFiniteLimits (𝟭 (Type _)))
  · exact (inferInstance : PreservesFiniteColimits (𝟭 (Type _)))
  · exact inferInstance
  · exact inferInstance
