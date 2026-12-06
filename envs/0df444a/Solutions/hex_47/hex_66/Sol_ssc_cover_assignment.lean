-- Prove2me | solution 1 for ssc_cover_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.58248+00:00
-- url     : https://prove2.me/submissions/5d7cc72c-43ab-463e-bcf5-67986975018b

import Definitions.hex_9e.hex_cb.Def_SscFamilies


theorem solution {n m : ℕ} (sets : Fin m → Finset (Fin n)) (r : ℕ) :
    (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
    (∃ assign : Fin n → Fin m, (∀ u, u ∈ sets (assign u)) ∧
      (Finset.univ.image assign).card ≤ r) := by
  classical
  constructor
  · rintro ⟨S, hS, hcard⟩
    have chooseSet (u : Fin n) : ∃ i ∈ S, u ∈ sets i := by
      apply Finset.mem_biUnion.mp
      change u ∈ Ssc.covered sets S
      rw [hS]
      exact Finset.mem_univ u
    choose a ha hit using chooseSet
    refine ⟨a, hit, (Finset.card_le_card ?_).trans hcard⟩
    intro i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact ha u
  · rintro ⟨a, hit, hcard⟩
    refine ⟨Finset.univ.image a, Finset.eq_univ_of_forall (fun u => ?_), hcard⟩
    exact Finset.mem_biUnion.mpr ⟨a u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, hit u⟩
