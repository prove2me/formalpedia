-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_regions_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:39:36.18913+00:00
-- url     : https://prove2.me/submissions/d99f876e-c2d4-41d3-849b-f9a7bafbd2eb

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

set_option autoImplicit false

-- vertices: 0 = root q, 1..4 = terminals, 5 = nontarget x
-- arcs: q → x (1), q → i (1), x → i (10) for every terminal i
theorem solution :
    let cap : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let f : Finset (Fin 6) → ℤ := fun X => X.sum fun v => (Finset.univ \ X).sum fun u => cap u v
    -- (i) {x,1,2} is the unique minimizer of f(X) - 5 |J₁ ∩ X| over nonroot X, J₁ = {1,2}
    (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      f {5, 1, 2} - 5 * (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card ≤
        f X - 5 * (({1, 2} : Finset (Fin 6)) ∩ X).card ∧
      (f X - 5 * (({1, 2} : Finset (Fin 6)) ∩ X).card =
        f {5, 1, 2} - 5 * (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card → X = {5, 1, 2})) ∧
    -- (ii) {x,3,4} is the unique minimizer for J₂ = {3,4}
    (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      f {5, 3, 4} - 5 * (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card ≤
        f X - 5 * (({3, 4} : Finset (Fin 6)) ∩ X).card ∧
      (f X - 5 * (({3, 4} : Finset (Fin 6)) ∩ X).card =
        f {5, 3, 4} - 5 * (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card → X = {5, 3, 4})) ∧
    -- (iii) the two regions share x and their surviving terminal counts add to four
    (5 : Fin 6) ∈ ({5, 1, 2} : Finset (Fin 6)) ∩ {5, 3, 4} ∧
    (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card + (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card = 4 ∧
    -- (iv) every terminal i has minimum q-to-i cut value two, witnessed by {i, x}
    (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 →
      (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X → i ∈ X → 2 ≤ f X) ∧ f {i, 5} = 2) := by
  intro cap f
  simp only [cap, f]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
