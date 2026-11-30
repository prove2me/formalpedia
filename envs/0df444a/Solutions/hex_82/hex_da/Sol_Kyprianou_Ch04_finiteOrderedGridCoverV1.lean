-- Prove2me | solution 1 for Kyprianou.Ch04.finiteOrderedGridCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:40:01.353508+00:00
-- url     : https://prove2.me/submissions/391300b1-06fb-4ee6-a903-337fc70b6021

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- A finite nonempty linearly ordered set has a monotone natural-number enumeration clamped at its last element. -/
theorem solution {α : Type} [LinearOrder α] (S : Finset α) (hS : S.Nonempty) :
    ∃ u : ℕ → α, Monotone u ∧ (∀ i, u i ∈ S) ∧
      ∀ x ∈ S, ∃ i ≤ S.card-1, u i = x := by
  classical
  have hp : 0 < S.card := Finset.card_pos.mpr hS
  let v (i : ℕ) : Fin S.card := ⟨min i (S.card-1), by omega⟩
  let e := S.orderEmbOfFin (k := S.card) rfl
  refine ⟨fun i => e (v i),?_,fun i => S.orderEmbOfFin_mem rfl (v i),?_⟩
  · intro i j hij
    apply e.monotone
    exact min_le_min_right _ hij
  · intro x hx
    have hr : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i,hi⟩ := hr
    have h : i.val ≤ S.card-1 := by omega
    refine ⟨i.val,h,?_⟩
    have hv : v i.val = i := Fin.ext (min_eq_left h)
    change e (v i.val) = x
    rw [hv,hi]
