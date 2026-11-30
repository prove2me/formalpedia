-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.figure_3_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:34:11.622126+00:00
-- url     : https://prove2.me/submissions/217a6ca1-a5d3-4e61-b7e3-bd66eb4a17bb

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace F3

def tl : Fin 8 → Fin 5 := ![0, 2, 1, 3, 0, 2, 0, 4]
def hd : Fin 8 → Fin 5 := ![1, 3, 2, 4, 1, 4, 2, 3]
def GG : DirectedGlobalMincut.Sampling.Graph 5 8 := ⟨tl, hd, Finset.univ⟩
def TT : Finset (Fin 8) := {0, 1, 2, 3}
def RR : Finset (Fin 8) := {4, 5, 6, 7}

lemma not_reach {A : Finset (Fin 8)} (C : Finset (Fin 5))
    (hC : ∀ e ∈ A, (GG.tail e ∈ C ↔ GG.head e ∈ C)) {u v : Fin 5} (hu : u ∈ C) (hv : v ∉ C) :
    ¬ UndirectedReach GG A u v := by
  intro h
  unfold UndirectedReach at h
  refine hv ?_
  clear hv
  induction h with
  | refl => exact hu
  | tail _ hst ih =>
    obtain ⟨e, he, h1 | h1⟩ := hst
    · rw [← h1.2]; exact (hC e he).1 (h1.1 ▸ ih)
    · rw [← h1.1]; exact (hC e he).2 (h1.2 ▸ ih)

lemma mem_path {f e : Fin 8} (hf : f ∈ TT) (C : Finset (Fin 5))
    (hC : ∀ a ∈ TT.erase f, (GG.tail a ∈ C ↔ GG.head a ∈ C))
    (hu : GG.tail e ∈ C) (hv : GG.head e ∉ C) : f ∈ pathEdges GG TT e := by
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, not_reach C hC hu hv⟩

lemma not_mem_path {f e a : Fin 8} (ha : a ∈ TT.erase f)
    (h : (GG.tail a = GG.tail e ∧ GG.head a = GG.head e)) : f ∉ pathEdges GG TT e := by
  unfold pathEdges
  rw [Finset.mem_filter]
  rintro ⟨_, hn⟩
  exact hn (Relation.ReflTransGen.single ⟨a, ha, Or.inl h⟩)

lemma treeT : IsTree GG 0 TT :=
  ⟨{ verts := Finset.univ, arcs := TT, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := by decide,
     inDeg_one := by
       intro v _ hv
       fin_cases v
       · exact absurd rfl hv
       · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨2, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨3, by decide, fun a ha => by revert a; decide⟩
     reach := by
       intro v _
       have s0 : Relation.ReflTransGen (fun x y => ∃ a ∈ TT, GG.tail a = x ∧ GG.head a = y) 0 1 :=
         Relation.ReflTransGen.single ⟨0, by decide, rfl, rfl⟩
       have s1 := s0.tail (⟨2, by decide, rfl, rfl⟩ : ∃ a ∈ TT, GG.tail a = 1 ∧ GG.head a = 2)
       have s2 := s1.tail (⟨1, by decide, rfl, rfl⟩ : ∃ a ∈ TT, GG.tail a = 2 ∧ GG.head a = 3)
       have s3 := s2.tail (⟨3, by decide, rfl, rfl⟩ : ∃ a ∈ TT, GG.tail a = 3 ∧ GG.head a = 4)
       fin_cases v
       · exact Relation.ReflTransGen.refl
       · exact s0
       · exact s1
       · exact s2
       · exact s3 }, rfl, rfl, rfl⟩

lemma treeR : IsTree GG 0 RR :=
  ⟨{ verts := Finset.univ, arcs := RR, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := by decide,
     inDeg_one := by
       intro v _ hv
       fin_cases v
       · exact absurd rfl hv
       · exact ⟨4, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨6, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨7, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨5, by decide, fun a ha => by revert a; decide⟩
     reach := by
       intro v _
       have s0 : Relation.ReflTransGen (fun x y => ∃ a ∈ RR, GG.tail a = x ∧ GG.head a = y) 0 1 :=
         Relation.ReflTransGen.single ⟨4, by decide, rfl, rfl⟩
       have s1 : Relation.ReflTransGen (fun x y => ∃ a ∈ RR, GG.tail a = x ∧ GG.head a = y) 0 2 :=
         Relation.ReflTransGen.single ⟨6, by decide, rfl, rfl⟩
       have s2 := s1.tail (⟨5, by decide, rfl, rfl⟩ : ∃ a ∈ RR, GG.tail a = 2 ∧ GG.head a = 4)
       have s3 := s2.tail (⟨7, by decide, rfl, rfl⟩ : ∃ a ∈ RR, GG.tail a = 4 ∧ GG.head a = 3)
       fin_cases v
       · exact Relation.ReflTransGen.refl
       · exact s0
       · exact s1
       · exact s3
       · exact s2 }, rfl, rfl, rfl⟩

lemma p0 : (0 : Fin 8) ∈ pathEdges GG TT 4 := mem_path (by decide) {0} (by decide) (by decide) (by decide)
lemma p1 : (1 : Fin 8) ∈ pathEdges GG TT 5 := mem_path (by decide) {0, 1, 2} (by decide) (by decide) (by decide)
lemma p2 : (2 : Fin 8) ∈ pathEdges GG TT 6 := mem_path (by decide) {0, 1} (by decide) (by decide) (by decide)
lemma p3 : (3 : Fin 8) ∈ pathEdges GG TT 7 := mem_path (by decide) {4} (by decide) (by decide) (by decide)
lemma p3' : (3 : Fin 8) ∈ pathEdges GG TT 5 := mem_path (by decide) {0, 1, 2, 3} (by decide) (by decide) (by decide)
lemma n2 : (2 : Fin 8) ∉ pathEdges GG TT 4 := not_mem_path (a := 0) (by decide) ⟨rfl, rfl⟩
lemma n3 : (3 : Fin 8) ∉ pathEdges GG TT 4 := not_mem_path (a := 0) (by decide) ⟨rfl, rfl⟩

theorem main : ∃ G : DirectedGlobalMincut.Sampling.Graph 5 8,
    G.tail = ![0, 2, 1, 3, 0, 2, 0, 4] ∧ G.head = ![1, 3, 2, 4, 1, 4, 2, 3] ∧ G.arcs = Finset.univ ∧
    IsTree G 0 {0, 1, 2, 3} ∧ IsTree G 0 {4, 5, 6, 7} ∧
    (0 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 4 ∧ (1 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 5 ∧
    (2 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 6 ∧ (3 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 7 ∧
    ({4, 5, 6, 7} : Finset (Fin 8)).filter
        (fun e => ∃ f ∈ ({2, 3} : Finset (Fin 8)), f ∈ pathEdges G {0, 1, 2, 3} e) = {5, 6, 7} := by
  refine ⟨GG, rfl, rfl, rfl, treeT, treeR, p0, p1, p2, p3, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · rintro ⟨h1 | h1 | h1 | h1, h2⟩
    · subst h1
      exfalso
      rcases h2 with h | h
      · exact n2 h
      · exact n3 h
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rintro (h | h | h) <;> subst h
    · exact ⟨Or.inr (Or.inl rfl), Or.inr p3'⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl p2⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr p3⟩

end F3

theorem solution : ∃ G : DirectedGlobalMincut.Sampling.Graph 5 8,
    G.tail = ![0, 2, 1, 3, 0, 2, 0, 4] ∧ G.head = ![1, 3, 2, 4, 1, 4, 2, 3] ∧ G.arcs = Finset.univ ∧
    IsTree G 0 {0, 1, 2, 3} ∧ IsTree G 0 {4, 5, 6, 7} ∧
    (0 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 4 ∧ (1 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 5 ∧
    (2 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 6 ∧ (3 : Fin 8) ∈ pathEdges G {0, 1, 2, 3} 7 ∧
    ({4, 5, 6, 7} : Finset (Fin 8)).filter
        (fun e => ∃ f ∈ ({2, 3} : Finset (Fin 8)), f ∈ pathEdges G {0, 1, 2, 3} e) = {5, 6, 7} :=
  F3.main
