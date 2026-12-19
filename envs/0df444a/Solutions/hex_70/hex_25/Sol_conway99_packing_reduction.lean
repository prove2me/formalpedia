-- Prove2me | solution 1 for conway99_packing_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:26:31.80503+00:00
-- url     : https://prove2.me/submissions/dbd99222-cf37-48e8-bdd8-91dfeab13b24

import Mathlib

open SimpleGraph

theorem solution
    (h1 : ∃ G : SimpleGraph (Fin 99), (∀ x, (G.neighborSet x).ncard = 14) ∧
      ∀ x y, x ≠ y → (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1) ∧
        (¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2))
    (h2 : ∀ G : SimpleGraph (Fin 99), (∀ x, (G.neighborSet x).ncard = 14) →
      (∀ x y, x ≠ y → (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1) ∧
        (¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2)) →
      G.LocallyLinear ∧
        Pairwise (fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2)) :
    ∃ G : SimpleGraph (Fin 99), G.LocallyLinear ∧
      Pairwise (fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2) := by
  obtain ⟨G, hreg, hbd⟩ := h1
  exact ⟨G, h2 G hreg hbd⟩
