-- Prove2me | solution 1 for SteinbergFalse.Counterexample.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T08:48:53.002904+00:00
-- url     : https://prove2.me/submissions/08ab1793-0be7-40ae-87f6-28dfa3dcaf40

import Mathlib
import Definitions.hex_aa.hex_89.Def_SteinbergFalse_Counterexample_NoFourFiveCycle
import Definitions.hex_2b.hex_47.Def_SteinbergFalse_Counterexample_G2
import Definitions.hex_89.hex_b5.Def_SteinbergFalse_Counterexample_G
import Theorems.hex_37.hex_94.Thm_SteinbergFalse_Counterexample_lemma_1
import Theorems.hex_93.hex_0b.Thm_SteinbergFalse_Counterexample_G_noFourFiveCycle

set_option maxRecDepth 100000

namespace SteinbergFalse.Counterexample

open SimpleGraph

/-! ### Ordered edge lists -/

/-- All ordered pairs of adjacent vertices in `G₁`. -/
def g1Pairs : List (Fin 15 × Fin 15) :=
  [(0, 5), (5, 0), (0, 6), (6, 0), (5, 6), (6, 5), (1, 4), (4, 1), (1, 3), (3, 1),
   (3, 4), (4, 3), (2, 7), (7, 2), (2, 8), (8, 2), (7, 8), (8, 7), (4, 5), (5, 4),
   (4, 10), (10, 4), (5, 10), (10, 5), (6, 7), (7, 6), (6, 11), (11, 6), (7, 11), (11, 7),
   (3, 9), (9, 3), (8, 9), (9, 8), (9, 12), (12, 9), (10, 13), (13, 10), (11, 14), (14, 11),
   (12, 13), (13, 12), (13, 14), (14, 13), (12, 14), (14, 12)]

/-- All ordered pairs of the triangle `d e f` in `G₂`. -/
def triPairs : List (Fin 42 × Fin 42) :=
  [(3, 4), (4, 3), (4, 5), (5, 4), (3, 5), (5, 3)]

/-- The ordered pairs of the `k`-th copy of `G₁` inside `G₂`. -/
def imgPairs (k : Fin 3) : List (Fin 42 × Fin 42) :=
  g1Pairs.map (fun p => (copy2Fun k p.1, copy2Fun k p.2))

/-- All ordered pairs of adjacent vertices in `G₂`. -/
def edgePairsG2 : List (Fin 42 × Fin 42) :=
  imgPairs 0 ++ imgPairs 1 ++ imgPairs 2 ++ triPairs

/-! ### `G₁` adjacency is membership in `g1Pairs` -/

theorem g1Pairs_diag : ∀ p ∈ g1Pairs, p.1 ≠ p.2 := by decide

set_option maxRecDepth 10000 in
theorem mem_set_iff_mem_pairs (u v : Fin 15) :
    s(u, v) ∈ ({s(0, 5), s(0, 6), s(5, 6), s(1, 4), s(1, 3), s(3, 4), s(2, 7), s(2, 8),
        s(7, 8), s(4, 5), s(4, 10), s(5, 10), s(6, 7), s(6, 11), s(7, 11), s(3, 9),
        s(8, 9), s(9, 12), s(10, 13), s(11, 14), s(12, 13), s(13, 14), s(12, 14)} :
        Set (Sym2 (Fin 15))) ↔ (u, v) ∈ g1Pairs := by
  revert u v
  decide

theorem G1_adj_iff (u v : Fin 15) : G1.Adj u v ↔ (u, v) ∈ g1Pairs := by
  unfold G1
  rw [SimpleGraph.fromEdgeSet_adj, mem_set_iff_mem_pairs]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, g1Pairs_diag (u, v) h⟩

/-! ### `G₂` adjacency is membership in `edgePairsG2` -/

set_option maxRecDepth 10000 in
theorem tri_mem_iff (u v : Fin 42) :
    (u, v) ∈ triPairs ↔ s(u, v) ∈ ({s(3, 4), s(4, 5), s(3, 5)} : Set (Sym2 (Fin 42))) := by
  revert u v
  decide

theorem triPairs_diag : ∀ p ∈ triPairs, p.1 ≠ p.2 := by decide

theorem adj_mem_edges {u v : Fin 42} (h : G2.Adj u v) : (u, v) ∈ edgePairsG2 := by
  unfold G2 at h
  rw [SimpleGraph.sup_adj] at h
  rcases h with h | h
  · rw [SimpleGraph.iSup_adj] at h
    obtain ⟨k, hk⟩ := h
    rw [SimpleGraph.map_adj] at hk
    obtain ⟨u', v', huv, rfl, rfl⟩ := hk
    have hm : (u', v') ∈ g1Pairs := (G1_adj_iff u' v').mp huv
    have hmem : (copy2Fun k u', copy2Fun k v') ∈ imgPairs k :=
      List.mem_map.mpr ⟨(u', v'), hm, rfl⟩
    show (copy2Fun k u', copy2Fun k v') ∈ edgePairsG2
    unfold edgePairsG2
    rw [List.mem_append, List.mem_append, List.mem_append]
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl hmem))
    · exact Or.inl (Or.inl (Or.inr hmem))
    · exact Or.inl (Or.inr hmem)
  · rw [SimpleGraph.fromEdgeSet_adj] at h
    have hm : (u, v) ∈ triPairs := (tri_mem_iff u v).mpr h.1
    show (u, v) ∈ edgePairsG2
    unfold edgePairsG2
    rw [List.mem_append, List.mem_append, List.mem_append]
    exact Or.inr hm

theorem mem_edges_adj {u v : Fin 42} (h : (u, v) ∈ edgePairsG2) : G2.Adj u v := by
  unfold edgePairsG2 at h
  rw [List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    have hadj : G1.Adj p.1 p.2 := (G1_adj_iff p.1 p.2).mpr hp
    have hmap : (G1.map (copy2 0)).Adj (copy2Fun 0 p.1) (copy2Fun 0 p.2) := by
      rw [SimpleGraph.map_adj]
      exact ⟨p.1, p.2, hadj, rfl, rfl⟩
    have hle : G1.map (copy2 0) ≤ G2 := by
      unfold G2
      exact le_sup_of_le_left (le_iSup (fun k : Fin 3 => G1.map (copy2 k)) 0)
    have := hle hmap
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact this
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    have hadj : G1.Adj p.1 p.2 := (G1_adj_iff p.1 p.2).mpr hp
    have hmap : (G1.map (copy2 1)).Adj (copy2Fun 1 p.1) (copy2Fun 1 p.2) := by
      rw [SimpleGraph.map_adj]
      exact ⟨p.1, p.2, hadj, rfl, rfl⟩
    have hle : G1.map (copy2 1) ≤ G2 := by
      unfold G2
      exact le_sup_of_le_left (le_iSup (fun k : Fin 3 => G1.map (copy2 k)) 1)
    have := hle hmap
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact this
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    have hadj : G1.Adj p.1 p.2 := (G1_adj_iff p.1 p.2).mpr hp
    have hmap : (G1.map (copy2 2)).Adj (copy2Fun 2 p.1) (copy2Fun 2 p.2) := by
      rw [SimpleGraph.map_adj]
      exact ⟨p.1, p.2, hadj, rfl, rfl⟩
    have hle : G1.map (copy2 2) ≤ G2 := by
      unfold G2
      exact le_sup_of_le_left (le_iSup (fun k : Fin 3 => G1.map (copy2 k)) 2)
    have := hle hmap
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact this
  · have hset : s(u, v) ∈ ({s(3, 4), s(4, 5), s(3, 5)} : Set (Sym2 (Fin 42))) :=
      (tri_mem_iff u v).mp h
    have hne : u ≠ v := triPairs_diag (u, v) h
    unfold G2
    exact Or.inr ⟨hset, hne⟩

/-! ### Part (a): no 4- or 5-cycles -/

theorem map_copyG0_le : G2.map (copyG 0) ≤ G := by
  unfold G
  exact le_sup_of_le_left (le_iSup (fun k : Fin 4 => G2.map (copyG k)) 0)

def homG : G2 →g G :=
  ⟨copyGFun 0, by
    intro u v h
    refine map_copyG0_le ?_
    exact (SimpleGraph.map_adj (copyG 0) G2 (copyGFun 0 u) (copyGFun 0 v)).mpr
      ⟨u, v, h, rfl, rfl⟩⟩

theorem homG_injective : Function.Injective (⇑homG) := by
  intro x y h
  exact (copyG 0).injective h

theorem noFF_G2 : NoFourFiveCycle G2 := by
  intro v p hp
  have hcyc : (p.map homG).IsCycle := hp.map homG_injective
  have h := G_noFourFiveCycle (homG v) (p.map homG) hcyc
  simpa [SimpleGraph.Walk.length_map] using h

/-! ### Part (b): no 3-coloring puts `a`, `b`, `c` in one color class -/

def hom2 (k : Fin 3) : G1 →g G2 :=
  ⟨copy2Fun k, by
    intro u v h
    have hmap : (G1.map (copy2 k)).Adj (copy2Fun k u) (copy2Fun k v) := by
      rw [SimpleGraph.map_adj]
      exact ⟨u, v, h, rfl, rfl⟩
    unfold G2
    exact le_sup_of_le_left (le_iSup (fun k : Fin 3 => G1.map (copy2 k)) k) hmap⟩

theorem no_mono (C : G2.Coloring (Fin 3)) (h : C G2.a = C G2.b ∧ C G2.b = C G2.c) :
    False := by
  obtain ⟨h01, h12⟩ := h
  have hd : C 3 ≠ C 0 := by
    intro h3
    have hbad := lemma_1.2.1 (C.comp (hom2 0))
    apply hbad
    refine ⟨?_, ?_⟩
    · show C (copy2Fun 0 G1.a) = C (copy2Fun 0 G1.b)
      rw [show copy2Fun 0 G1.a = 3 from by decide,
        show copy2Fun 0 G1.b = 0 from by decide]
      exact h3
    · show C (copy2Fun 0 G1.b) = C (copy2Fun 0 G1.c)
      rw [show copy2Fun 0 G1.b = 0 from by decide,
        show copy2Fun 0 G1.c = 1 from by decide]
      exact h01
  have hf : C 5 ≠ C 0 := by
    intro h5
    have hbad := lemma_1.2.1 (C.comp (hom2 1))
    apply hbad
    refine ⟨?_, ?_⟩
    · show C (copy2Fun 1 G1.a) = C (copy2Fun 1 G1.b)
      rw [show copy2Fun 1 G1.a = 5 from by decide,
        show copy2Fun 1 G1.b = 0 from by decide]
      exact h5
    · show C (copy2Fun 1 G1.b) = C (copy2Fun 1 G1.c)
      rw [show copy2Fun 1 G1.b = 0 from by decide,
        show copy2Fun 1 G1.c = 2 from by decide]
      exact h01.trans h12
  have he : C 4 ≠ C 0 := by
    intro h4
    have hbad := lemma_1.2.1 (C.comp (hom2 2))
    apply hbad
    refine ⟨?_, ?_⟩
    · show C (copy2Fun 2 G1.a) = C (copy2Fun 2 G1.b)
      rw [show copy2Fun 2 G1.a = 4 from by decide,
        show copy2Fun 2 G1.b = 1 from by decide]
      exact h4.trans h01
    · show C (copy2Fun 2 G1.b) = C (copy2Fun 2 G1.c)
      rw [show copy2Fun 2 G1.b = 1 from by decide,
        show copy2Fun 2 G1.c = 2 from by decide]
      exact h12
  have hcard : ({C 3, C 4, C 5} : Finset (Fin 3)).card ≤ 2 := by
    have hsub : ({C 3, C 4, C 5} : Finset (Fin 3)) ⊆ Finset.univ.erase (C 0) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa using hd
      · simpa using he
      · simpa using hf
    have h2 : (Finset.univ.erase (C 0) : Finset (Fin 3)).card = 2 := by simp
    calc ({C 3, C 4, C 5} : Finset (Fin 3)).card
        ≤ (Finset.univ.erase (C 0) : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 2 := h2
  have hne : ¬ (C 3 ≠ C 4 ∧ C 3 ≠ C 5 ∧ C 4 ≠ C 5) := by
    intro ⟨h34, h35, h45⟩
    have h3 : ({C 3, C 4, C 5} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h34, h35]),
        Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
    omega
  have key : C 3 = C 4 ∨ C 3 = C 5 ∨ C 4 = C 5 := by
    by_contra hc
    push_neg at hc
    exact hne hc
  have e34 : G2.Adj 3 4 := mem_edges_adj (by decide)
  have e45 : G2.Adj 4 5 := mem_edges_adj (by decide)
  have e35 : G2.Adj 3 5 := mem_edges_adj (by decide)
  rcases key with h | h | h
  · exact C.valid e34 h
  · exact C.valid e35 h
  · exact C.valid e45 h

/-! ### Part (c): the three contact vertices are pairwise at distance four -/

theorem adj_edges_lip (l : Fin 42 → Nat)
    (hl : ∀ u v : Fin 42, G2.Adj u v → l v ≤ l u + 1) :
    ∀ {u v : Fin 42} (p : G2.Walk u v), l v ≤ l u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | cons h p ih =>
      have h1 : l _ ≤ l _ + 1 := hl _ _ h
      simp only [SimpleGraph.Walk.length_cons]
      omega

theorem dist_ge_lay (l : Fin 42 → Nat)
    (hl : ∀ u v : Fin 42, G2.Adj u v → l v ≤ l u + 1)
    {u v : Fin 42} (w : G2.Walk u v) : l v - l u ≤ G2.dist u v := by
  rw [SimpleGraph.dist_eq_sInf]
  have hne : (Set.range (fun p : G2.Walk u v => p.length)).Nonempty := ⟨_, ⟨w, rfl⟩⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨p, hp⟩ := hmem
  have hb := adj_edges_lip l hl p
  have hsub : l v - l u ≤ p.length := Nat.sub_le_iff_le_add.mpr (by omega)
  rwa [← hp]

/-- BFS layer function from vertex `0` (used for `d(0,1)` and `d(0,2)`). -/
def lay0 : Fin 42 → Nat :=
  ![0, 4, 4, 3, 4, 3, 1, 1, 2, 3, 4, 3, 2, 2, 4, 3, 3, 4, 1, 1, 2, 3, 4, 3, 2, 2, 4, 3, 3,
    4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7]

/-- BFS layer function from vertex `1` (used for `d(1,2)`). -/
def lay1 : Fin 42 → Nat :=
  ![4, 0, 4, 3, 3, 4, 3, 4, 3, 2, 1, 1, 2, 4, 2, 3, 4, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7,
    7, 1, 1, 2, 3, 4, 3, 2, 2, 4, 3, 3, 4]

theorem lay0_lip_tab : edgePairsG2.all (fun p => decide (lay0 p.2 ≤ lay0 p.1 + 1)) = true := by
  decide

theorem lay1_lip_tab : edgePairsG2.all (fun p => decide (lay1 p.2 ≤ lay1 p.1 + 1)) = true := by
  decide

theorem lay0_lip (u v : Fin 42) (h : G2.Adj u v) : lay0 v ≤ lay0 u + 1 := by
  have hm := adj_mem_edges h
  have := List.all_eq_true.mp lay0_lip_tab (u, v) hm
  simpa using of_decide_eq_true this

theorem lay1_lip (u v : Fin 42) (h : G2.Adj u v) : lay1 v ≤ lay1 u + 1 := by
  have hm := adj_mem_edges h
  have := List.all_eq_true.mp lay1_lip_tab (u, v) hm
  simpa using of_decide_eq_true this

def w01 : G2.Walk 0 1 :=
  .cons (mem_edges_adj (u := 0) (v := 6) (by decide))
    (.cons (mem_edges_adj (u := 6) (v := 12) (by decide))
      (.cons (mem_edges_adj (u := 12) (v := 11) (by decide))
        (.cons (mem_edges_adj (u := 11) (v := 1) (by decide)) .nil)))

def w02 : G2.Walk 0 2 :=
  .cons (mem_edges_adj (u := 0) (v := 18) (by decide))
    (.cons (mem_edges_adj (u := 18) (v := 24) (by decide))
      (.cons (mem_edges_adj (u := 24) (v := 23) (by decide))
        (.cons (mem_edges_adj (u := 23) (v := 2) (by decide)) .nil)))

def w12 : G2.Walk 1 2 :=
  .cons (mem_edges_adj (u := 1) (v := 30) (by decide))
    (.cons (mem_edges_adj (u := 30) (v := 36) (by decide))
      (.cons (mem_edges_adj (u := 36) (v := 35) (by decide))
        (.cons (mem_edges_adj (u := 35) (v := 2) (by decide)) .nil)))

theorem dist01 : G2.dist 0 1 = 4 := by
  apply le_antisymm
  · have hl := SimpleGraph.dist_le w01
    have hlen : w01.length = 4 := by simp [w01]
    omega
  · have := dist_ge_lay lay0 lay0_lip w01
    have h0 : lay0 0 = 0 := by decide
    have h1 : lay0 1 = 4 := by decide
    omega

theorem dist02 : G2.dist 0 2 = 4 := by
  apply le_antisymm
  · have hl := SimpleGraph.dist_le w02
    have hlen : w02.length = 4 := by simp [w02]
    omega
  · have := dist_ge_lay lay0 lay0_lip w02
    have h0 : lay0 0 = 0 := by decide
    have h2 : lay0 2 = 4 := by decide
    omega

theorem dist12 : G2.dist 1 2 = 4 := by
  apply le_antisymm
  · have hl := SimpleGraph.dist_le w12
    have hlen : w12.length = 4 := by simp [w12]
    omega
  · have := dist_ge_lay lay1 lay1_lip w12
    have h1 : lay1 1 = 0 := by decide
    have h2 : lay1 2 = 4 := by decide
    omega

/-- Lemma 2: `G₂` has no 4- or 5-cycle, no 3-coloring puts `a`, `b`, `c` in one color
class, and the three contact vertices are pairwise at distance four. -/
theorem lemma_2 :
    NoFourFiveCycle G2 ∧
      (∀ C : G2.Coloring (Fin 3), ¬ (C G2.a = C G2.b ∧ C G2.b = C G2.c)) ∧
      G2.dist G2.a G2.b = 4 ∧ G2.dist G2.a G2.c = 4 ∧ G2.dist G2.b G2.c = 4 :=
  ⟨noFF_G2, no_mono, dist01, dist02, dist12⟩

end SteinbergFalse.Counterexample
theorem solution :
    SteinbergFalse.Counterexample.NoFourFiveCycle SteinbergFalse.Counterexample.G2 ∧
      (∀ C : SteinbergFalse.Counterexample.G2.Coloring (Fin 3),
        ¬ (C SteinbergFalse.Counterexample.G2.a = C SteinbergFalse.Counterexample.G2.b ∧
          C SteinbergFalse.Counterexample.G2.b = C SteinbergFalse.Counterexample.G2.c)) ∧
      SteinbergFalse.Counterexample.G2.dist SteinbergFalse.Counterexample.G2.a
        SteinbergFalse.Counterexample.G2.b = 4 ∧
      SteinbergFalse.Counterexample.G2.dist SteinbergFalse.Counterexample.G2.a
        SteinbergFalse.Counterexample.G2.c = 4 ∧
      SteinbergFalse.Counterexample.G2.dist SteinbergFalse.Counterexample.G2.b
        SteinbergFalse.Counterexample.G2.c = 4 :=
  SteinbergFalse.Counterexample.lemma_2
