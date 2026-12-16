-- Prove2me | solution 1 for Sublemma.Combinatorics.restrictDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:45:01.128016+00:00
-- url     : https://prove2.me/submissions/72c118e6-fe33-4dad-b8ca-d17a1f755e97

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

open SimpleGraph

theorem solution {V W ι : Type*} [Finite W] {G : SimpleGraph V} {F : SimpleGraph W}
    (e : V ↪ W) (he : ∀ u v, G.Adj u v → F.Adj (e u) (e v))
    (D : ι → SimpleGraph W) {d : ℕ}
    (hD : ∀ i, (D i).IsAcyclic ∧ ∀ w, ((D i).neighborSet w).ncard ≤ d)
    (part : ∀ u v, F.Adj u v ↔ ∃! i, (D i).Adj u v) :
    ∃ E : ι → SimpleGraph V,
      (∀ i, (E i).IsAcyclic ∧ (∀ v, ((E i).neighborSet v).ncard ≤ d) ∧ E i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (E i).Adj u v := by
  refine ⟨fun i => G ⊓ (D i).comap e, fun i => ⟨?_, ?_, inf_le_left⟩, ?_⟩
  · exact ((hD i).1.of_comap e).anti inf_le_right
  · intro v
    exact (Set.ncard_le_ncard_of_injOn e (fun _ hw => hw.2) e.injective.injOn
      (Set.toFinite ((D i).neighborSet (e v)))).trans ((hD i).2 _)
  · intro u v
    constructor
    · intro h
      obtain ⟨i, hi, uniq⟩ := (part _ _).mp (he u v h)
      exact ⟨i, ⟨h, hi⟩, fun j hj => uniq j hj.2⟩
    · rintro ⟨_, h, _⟩
      exact h.1
