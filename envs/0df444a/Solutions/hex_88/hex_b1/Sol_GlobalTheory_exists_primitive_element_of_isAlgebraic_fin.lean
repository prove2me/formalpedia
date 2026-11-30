-- Prove2me | solution 1 for GlobalTheory.exists_primitive_element_of_isAlgebraic_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:49:59.815451+00:00
-- url     : https://prove2.me/submissions/159b582f-f07d-4600-b70f-13eb2e3a53b8

import Mathlib
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K C : Type) [Field K] [CharZero K]
    [Field C] [Algebra K C] (m : ℕ) (a : Fin m → C) (ha : ∀ j, IsAlgebraic K (a j)) :
    ∃ α : C, IsAlgebraic K α ∧ ∀ j, a j ∈ IntermediateField.adjoin K {α} := by
  classical
  let E := IntermediateField.adjoin K (Set.range a)
  haveI : FiniteDimensional K E := by
    haveI : Finite (Set.range a) := Set.finite_range a
    exact IntermediateField.finiteDimensional_adjoin (fun x hx => by
      obtain ⟨j, rfl⟩ := hx
      exact (ha j).isIntegral)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have hmap := congrArg (IntermediateField.map E.val) hβ
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
  refine ⟨E.val β, ((Algebra.IsIntegral.isIntegral (R := K) β).map E.val).isAlgebraic, ?_⟩
  intro j
  rw [hmap]
  rw [IntermediateField.mem_map]
  exact ⟨⟨a j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩, trivial, rfl⟩
end GlobalTheory
