-- Prove2me | solution 1 for PvsNP.boolean_projection_fiber_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:11:11.353366+00:00
-- url     : https://prove2.me/submissions/95fea9d7-31b6-405a-8c8e-f6b2f5caa563

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution {Coordinate : Type} [Fintype Coordinate]
    [DecidableEq Coordinate] (fixed : Finset Coordinate) (reference : Coordinate → Bool) :
    Fintype.card {a : Coordinate → Bool // ∀ i ∈ fixed, a i = reference i} =
      2 ^ (Fintype.card Coordinate - fixed.card) := by
  let free : Finset Coordinate := Finset.univ \ fixed
  have memFree (i : Coordinate) : i ∈ free ↔ i ∉ fixed := by simp [free]
  let e : {a : Coordinate → Bool // ∀ i ∈ fixed, a i = reference i} ≃ (free → Bool) := {
    toFun := fun a i => a.val i
    invFun := fun b => ⟨fun i => if h : i ∈ free then b ⟨i, h⟩ else reference i, by
      intro i inside
      exact dif_neg (fun hf => (memFree i).mp hf inside)⟩
    left_inv := by
      intro a
      apply Subtype.ext
      funext i
      by_cases outside : i ∈ free
      · simp [outside]
      · have inside : i ∈ fixed := by
          by_contra! no
          exact outside ((memFree i).mpr no)
        simpa [outside] using (a.prop i inside).symm
    right_inv := by
      intro b
      funext i
      simp [i.prop] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  simp [free]
