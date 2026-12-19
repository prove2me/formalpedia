-- Prove2me | solution 1 for SimpleGraph.isDegenerate_iff_exists_equiv_fin
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:28.912254+00:00
-- url     : https://prove2.me/submissions/b6457e2d-ed05-406b-b476-abc388d8bc55

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}
theorem solution {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsDegeneracyOrdering d ord := by
  refine ⟨fun ⟨ord, hord⟩ ↦ ⟨Nat.card V, ord, hord⟩, fun ⟨n, ord, hord⟩ ↦ ?_⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have heq : ({j : Fin (Nat.card V) | j < i ∧ G.Adj (e j) (e i)} : Set (Fin (Nat.card V))) =
      (Fin.castOrderIso hcard).symm '' ({j : Fin n | j < Fin.castOrderIso hcard i ∧
        G.Adj (ord j) (ord (Fin.castOrderIso hcard i))} : Set (Fin n)) := by
    ext j
    refine ⟨fun hj ↦ ⟨Fin.castOrderIso hcard j,
      ⟨(Fin.castOrderIso hcard).lt_iff_lt.mpr hj.1, hj.2⟩, by simp⟩, ?_⟩
    rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
    exact ⟨(Fin.castOrderIso hcard).lt_iff_lt.mp (by simpa using hklt), by simpa [e] using hkadj⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castOrderIso hcard).symm.injective]
  exact hord (Fin.castOrderIso hcard i)
