-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.joint_network_cut_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:12.370131+00:00
-- url     : https://prove2.me/submissions/4e8c70de-63ea-4604-9609-f596acd3b732

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTJoint

lemma part (V S X : Finset ℕ) (hVS : V ⊆ S) (l : List Arc) (hl : ∀ e ∈ l, e.tail ∈ V ∧ e.head ∈ V) :
    (l.map fun e => if e.tail ∈ S \ X ∧ e.head ∈ X then e.capacity else 0) =
      (l.map fun e => if e.tail ∈ V \ (X ∩ V) ∧ e.head ∈ X ∩ V then e.capacity else 0) := by
  apply List.map_congr_left
  intro e he
  obtain ⟨h1, h2⟩ := hl e he
  have h3 : e.tail ∈ S := hVS h1
  simp [h1, h2, h3]

end CCTJoint

open CCTJoint in
theorem solution (G1 G2 : Network) (hV1 : G1.Valid) (hV2 : G2.Valid) (s t : ℕ)
    (hI : G1.vertices ∩ G2.vertices = {s, t}) :
    -- the joint network: disjoint copies sharing only the source s and the sink t
    let U : Network := ⟨G1.vertices ∪ G2.vertices, G1.arcs ++ G2.arcs⟩
    -- a joint cut is the tuple of its component cuts, and its value is their sum ...
    (∀ X : Finset ℕ, cut U X = cut G1 (X ∩ G1.vertices) + cut G2 (X ∩ G2.vertices)) ∧
    -- ... so every minimum joint s-t cut projects to a minimum s-t cut in every component
    (∀ X : Finset ℕ, OptimalPair U s t X →
      OptimalPair G1 s t (X ∩ G1.vertices) ∧ OptimalPair G2 s t (X ∩ G2.vertices)) := by
  intro U
  have hsI : s ∈ G1.vertices ∩ G2.vertices := by rw [hI]; simp
  have htI : t ∈ G1.vertices ∩ G2.vertices := by rw [hI]; simp
  have hboth : ∀ x, x ∈ G1.vertices → x ∈ G2.vertices → x = s ∨ x = t := by
    intro x h1 h2
    have : x ∈ G1.vertices ∩ G2.vertices := mem_inter.mpr ⟨h1, h2⟩
    rw [hI] at this
    simpa using this
  have hdec : ∀ X : Finset ℕ, cut U X = cut G1 (X ∩ G1.vertices) + cut G2 (X ∩ G2.vertices) := by
    intro X
    show weight U ((G1.vertices ∪ G2.vertices) \ X) X =
      weight G1 (G1.vertices \ (X ∩ G1.vertices)) (X ∩ G1.vertices) +
        weight G2 (G2.vertices \ (X ∩ G2.vertices)) (X ∩ G2.vertices)
    unfold weight
    rw [show U.arcs = G1.arcs ++ G2.arcs from rfl, List.map_append, List.sum_append,
      part G1.vertices _ X subset_union_left G1.arcs (fun e he => ⟨(hV1 e he).1, (hV1 e he).2.1⟩),
      part G2.vertices _ X subset_union_right G2.arcs (fun e he => ⟨(hV2 e he).1, (hV2 e he).2.1⟩)]
  refine ⟨hdec, ?_⟩
  intro X hX
  obtain ⟨⟨⟨hXU, -, hsX⟩, htX⟩, hmin⟩ := hX
  have hs1 := (mem_inter.mp hsI).1
  have hs2 := (mem_inter.mp hsI).2
  have ht1 := (mem_inter.mp htI).1
  have ht2 := (mem_inter.mp htI).2
  constructor
  · refine ⟨⟨⟨inter_subset_right, ⟨t, mem_inter.mpr ⟨htX, ht1⟩⟩,
      fun h => hsX (mem_inter.mp h).1⟩, mem_inter.mpr ⟨htX, ht1⟩⟩, ?_⟩
    rintro Y1 ⟨⟨hY1V, -, hsY1⟩, htY1⟩
    let Y := Y1 ∪ (X ∩ G2.vertices)
    have hYp : PairSide U s t Y := by
      refine ⟨⟨?_, ⟨t, mem_union_left _ htY1⟩, ?_⟩, mem_union_left _ htY1⟩
      · intro x hx
        rcases mem_union.mp hx with h | h
        · exact mem_union_left _ (hY1V h)
        · exact mem_union_right _ (mem_inter.mp h).2
      · intro h
        rcases mem_union.mp h with h | h
        · exact hsY1 h
        · exact hsX (mem_inter.mp h).1
    have hY1 : Y ∩ G1.vertices = Y1 := by
      ext x
      simp only [Y, mem_inter, mem_union]
      constructor
      · rintro ⟨h | ⟨hxX, hx2⟩, hx1⟩
        · exact h
        · rcases hboth x hx1 hx2 with rfl | rfl
          · exact absurd hxX hsX
          · exact htY1
      · intro h
        exact ⟨Or.inl h, hY1V h⟩
    have hY2 : Y ∩ G2.vertices = X ∩ G2.vertices := by
      ext x
      simp only [Y, mem_inter, mem_union]
      constructor
      · rintro ⟨h | ⟨hxX, hx2⟩, hx2'⟩
        · rcases hboth x (hY1V h) hx2' with rfl | rfl
          · exact absurd h hsY1
          · exact ⟨htX, hx2'⟩
        · exact ⟨hxX, hx2⟩
      · rintro ⟨hxX, hx2⟩
        exact ⟨Or.inr ⟨hxX, hx2⟩, hx2⟩
    have := hmin Y hYp
    rw [hdec X, hdec Y, hY1, hY2] at this
    linarith
  · refine ⟨⟨⟨inter_subset_right, ⟨t, mem_inter.mpr ⟨htX, ht2⟩⟩,
      fun h => hsX (mem_inter.mp h).1⟩, mem_inter.mpr ⟨htX, ht2⟩⟩, ?_⟩
    rintro Y2 ⟨⟨hY2V, -, hsY2⟩, htY2⟩
    let Y := (X ∩ G1.vertices) ∪ Y2
    have hYp : PairSide U s t Y := by
      refine ⟨⟨?_, ⟨t, mem_union_right _ htY2⟩, ?_⟩, mem_union_right _ htY2⟩
      · intro x hx
        rcases mem_union.mp hx with h | h
        · exact mem_union_left _ (mem_inter.mp h).2
        · exact mem_union_right _ (hY2V h)
      · intro h
        rcases mem_union.mp h with h | h
        · exact hsX (mem_inter.mp h).1
        · exact hsY2 h
    have hY2 : Y ∩ G2.vertices = Y2 := by
      ext x
      simp only [Y, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hxX, hx1⟩ | h, hx2⟩
        · rcases hboth x hx1 hx2 with rfl | rfl
          · exact absurd hxX hsX
          · exact htY2
        · exact h
      · intro h
        exact ⟨Or.inr h, hY2V h⟩
    have hY1 : Y ∩ G1.vertices = X ∩ G1.vertices := by
      ext x
      simp only [Y, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hxX, hx1⟩ | h, hx1'⟩
        · exact ⟨hxX, hx1⟩
        · rcases hboth x hx1' (hY2V h) with rfl | rfl
          · exact absurd h hsY2
          · exact ⟨htX, hx1'⟩
      · rintro ⟨hxX, hx1⟩
        exact ⟨Or.inl ⟨hxX, hx1⟩, hx1⟩
    have := hmin Y hYp
    rw [hdec X, hdec Y, hY1, hY2] at this
    linarith
