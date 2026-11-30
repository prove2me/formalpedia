-- Prove2me | solution 1 for PvsNP.potential_component_merge
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T05:57:57.852622+00:00
-- url     : https://prove2.me/submissions/d135bfda-942c-47ff-aaa6-7c4af16513ad

import Mathlib.Tactic.Abel

set_option autoImplicit false

/-- An edge constraint between two previously independent components is
enforced by reassigning one component to the other representative and
shifting each of its offsets by one shared potential. -/
theorem solution {Vertex Root Value : Type}
    [DecidableEq Root] [AddCommGroup Value]
    (rep : Vertex → Root) (offset target : Vertex → Value)
    (u v : Vertex) (difference : Value) (distinct : rep u ≠ rep v) :
    let shift := difference + offset u - offset v
    let nextRep := fun i => if rep i = rep v then rep u else rep i
    let nextOffset := fun i => if rep i = rep v then offset i + shift else offset i
    ((∃ roots : Root → Value, ∀ i, target i = roots (rep i) + offset i) ∧
        target v - target u = difference) ↔
      ∃ roots : Root → Value, ∀ i, target i = roots (nextRep i) + nextOffset i := by
  dsimp only
  let shift := difference + offset u - offset v
  change ((∃ roots : Root → Value, ∀ i, target i = roots (rep i) + offset i) ∧
      target v - target u = difference) ↔
    ∃ roots : Root → Value, ∀ i,
      target i = roots (if rep i = rep v then rep u else rep i) +
        (if rep i = rep v then offset i + shift else offset i)
  constructor
  · rintro ⟨⟨roots, fit⟩, edge⟩
    have formula : roots (rep v) + offset v - (roots (rep u) + offset u) = difference := by
      rw [← fit v, ← fit u]
      exact edge
    have combine : roots (rep v) = roots (rep u) + shift := by
      calc
        roots (rep v) = (roots (rep v) + offset v - (roots (rep u) + offset u)) +
            (roots (rep u) + offset u - offset v) := by abel
        _ = roots (rep u) + shift := by rw [formula]; dsimp [shift]; abel
    refine ⟨roots, fun i => ?_⟩
    by_cases affected : rep i = rep v
    · simp only [affected, if_true]
      rw [fit i, affected, combine]
      abel
    · simpa only [affected, if_false] using fit i
  · rintro ⟨roots, fit⟩
    let old : Root → Value := fun r => if r = rep v then roots (rep u) + shift else roots r
    have restore (i : Vertex) : target i = old (rep i) + offset i := by
      have proved := fit i
      by_cases affected : rep i = rep v
      · simp only [affected, if_true] at proved
        rw [proved]
        simp only [old, affected, if_true]
        abel
      · simpa only [old, affected, if_false] using proved
    refine ⟨⟨old, restore⟩, ?_⟩
    rw [restore v, restore u]
    simp only [old, if_true, distinct, if_false]
    dsimp [shift]
    abel
