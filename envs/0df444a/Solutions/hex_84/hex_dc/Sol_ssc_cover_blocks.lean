-- Prove2me | solution 1 for ssc_cover_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:14.235142+00:00
-- url     : https://prove2.me/submissions/afadabc8-1f73-4f65-b85d-dc9e2fb16ca1

import Theorems.hex_47.hex_66.Thm_ssc_cover_assignment
import Definitions.hex_a2.hex_f6.Def_SscBlocks


theorem solution {n m z : ℕ} (sets : Fin m → Finset (Fin n)) (r : ℕ)
    (row : Fin m → Fin z) (col : Fin n → Fin z) :
    (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
    ∃ B : Ssc.Blocks n m z, Ssc.admissible sets row col B ∧ Ssc.coveredColumns col B ∧
      Finset.univ.sum (fun p => (Ssc.usedRow B p).card) ≤ r := by
  classical
  rw [ssc_cover_assignment]
  constructor
  · rintro ⟨a, hit, budget⟩
    let B : Ssc.Blocks n m z := fun p q =>
      (Finset.univ.filter (fun u : Fin n => row (a u) = p ∧ col u = q)).image (fun u => (a u,u))
    have edge {p q i u} : (i,u) ∈ B p q ↔ a u = i ∧ row (a u) = p ∧ col u = q := by
      constructor
      · intro h
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
        have vu := congrArg Prod.snd eq
        change v = u at vu
        subst u
        exact ⟨congrArg Prod.fst eq, (Finset.mem_filter.mp hv).2⟩
      · rintro ⟨rfl, hp, hq⟩
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hq⟩, rfl⟩
    refine ⟨B, ?_, ?_, ?_⟩
    · intro p q i u h
      obtain ⟨rfl, hp, hq⟩ := edge.mp h
      exact ⟨hp,hq,hit u⟩
    · intro u
      exact ⟨a u, ⟨row (a u),edge.mpr ⟨rfl,rfl,rfl⟩⟩,
        fun i ⟨_,h⟩ => (edge.mp h).1.symm⟩
    · let used := Finset.univ.image a
      have fiber (p) : Ssc.usedRow B p = used.filter (fun i => row i = p) := by
        ext i
        constructor
        · intro hi
          obtain ⟨⟨i',u⟩, h, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp h
          obtain ⟨rfl, hp, _⟩ := edge.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,hp⟩
        · intro hi
          obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
          obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨(a u,u), Finset.mem_biUnion.mpr
            ⟨col u, Finset.mem_univ _, edge.mpr ⟨rfl,hp,rfl⟩⟩,rfl⟩
      simp_rw [fiber]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      exact budget
  · rintro ⟨B, good, every, bound⟩
    choose a found _ using every
    choose part ha using found
    refine ⟨a, fun u => (good _ _ _ _ (ha u)).2.2, ?_⟩
    have sub : Finset.univ.image a ⊆ Finset.univ.biUnion (Ssc.usedRow B) := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨part u,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨(a u,u),Finset.mem_biUnion.mpr ⟨col u,Finset.mem_univ _,ha u⟩,rfl⟩⟩
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans bound)
