-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.lemma_3_2_i
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:00:16.151126+00:00
-- url     : https://prove2.me/submissions/4184e765-e58d-48a0-b72d-4a501ddc0b85

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_e0.hex_8e.Def_KColoringFaster_ListBootstrap_Normalization

open Classical

namespace KColoringFaster.ListBootstrap.L32i

theorem mem_bad_iff {n : ℕ} (L : Fin n → Finset ℕ) (x y : Fin n) :
    s(x, y) ∈ {e : Sym2 (Fin n) | ∃ u v, e = s(u, v) ∧ Disjoint (L u) (L v)} ↔
      Disjoint (L x) (L y) := by
  constructor
  · rintro ⟨u, v, h, hd⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · exact hd.symm
  · intro h; exact ⟨x, y, rfl, h⟩

theorem normGraph_adj {n : ℕ} (L : Fin n → Finset ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (normGraph L G).Adj x y ↔ G.Adj x y ∧ ¬ Disjoint (L x) (L y) := by
  unfold normGraph
  rw [SimpleGraph.deleteEdges_adj, mem_bad_iff]

theorem step_iff {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (u v : Fin n)
    (huv : G.Adj u v) (hd : Disjoint (L u) (L v)) (c : Fin n → ℕ) :
    IsListColoringOf (G.deleteEdges {s(u, v)}) L c ↔ IsListColoringOf G L c := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y hxy => ?_⟩
    by_cases he : s(x, y) = s(u, v)
    · intro hc
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hd (h1 x) (hc ▸ h1 y)
      · exact Finset.disjoint_left.mp hd (h1 y) (hc ▸ h1 x |> fun h => by rw [← hc]; exact h1 x)
    · exact h2 x y (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, by simpa using he⟩)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x y hxy => h2 x y (SimpleGraph.deleteEdges_adj.mp hxy).1⟩

theorem nstep_iff {n : ℕ} (L : Fin n → Finset ℕ) (G G' : SimpleGraph (Fin n))
    (h : NStep L G G') (c : Fin n → ℕ) : IsListColoringOf G' L c ↔ IsListColoringOf G L c := by
  obtain ⟨u, v, huv, hd, rfl⟩ := h
  exact step_iff G L u v huv hd c

theorem rtg_iff {n : ℕ} (L : Fin n → Finset ℕ) (G G' : SimpleGraph (Fin n))
    (h : Relation.ReflTransGen (NStep L) G G') (c : Fin n → ℕ) :
    IsListColoringOf G' L c ↔ IsListColoringOf G L c := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact (nstep_iff L _ _ hs c).trans ih

/-- Bad ordered pairs: adjacent with disjoint lists. -/
noncomputable def badPairs {n : ℕ} (L : Fin n → Finset ℕ) (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ Disjoint (L p.1) (L p.2)

theorem reach_norm {n : ℕ} (L : Fin n → Finset ℕ) :
    ∀ (m : ℕ) (G : SimpleGraph (Fin n)), (badPairs L G).card = m →
      Relation.ReflTransGen (NStep L) G (normGraph L G) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm
    by_cases hex : ∃ u v, G.Adj u v ∧ Disjoint (L u) (L v)
    · obtain ⟨u, v, huv, hd⟩ := hex
      set G1 := G.deleteEdges {s(u, v)} with hG1
      have hnorm : normGraph L G1 = normGraph L G := by
        ext x y
        rw [normGraph_adj, normGraph_adj, hG1, SimpleGraph.deleteEdges_adj]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          intro he
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h3 hd
          · exact h3 hd.symm
      have hsub : badPairs L G1 ⊂ badPairs L G := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, v), ?_, ?_⟩
          · simp [badPairs, huv, hd]
          · simp [badPairs, hG1, SimpleGraph.deleteEdges_adj]
        · intro p hp
          simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, hG1,
            SimpleGraph.deleteEdges_adj] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
      have hlt : (badPairs L G1).card < m := hm ▸ Finset.card_lt_card hsub
      have := ih _ hlt G1 rfl
      rw [hnorm] at this
      exact Relation.ReflTransGen.head ⟨u, v, huv, hd, rfl⟩ this
    · push Not at hex
      have : normGraph L G = G := by
        ext x y
        rw [normGraph_adj]
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, hex x y h⟩
      rw [this]

theorem reach_inv {n : ℕ} (L : Fin n → Finset ℕ) (G G' : SimpleGraph (Fin n))
    (h : Relation.ReflTransGen (NStep L) G G') :
    (∀ x y, G'.Adj x y → G.Adj x y) ∧
      ∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y) → G'.Adj x y := by
  induction h with
  | refl => exact ⟨fun _ _ h => h, fun _ _ h _ => h⟩
  | tail _ hs ih =>
    obtain ⟨u, v, huv, hd, rfl⟩ := hs
    refine ⟨fun x y hxy => ih.1 x y (SimpleGraph.deleteEdges_adj.mp hxy).1, fun x y hxy hnd => ?_⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨ih.2 x y hxy hnd, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnd hd
    · exact hnd hd.symm

end KColoringFaster.ListBootstrap.L32i

open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.L32i in
theorem solution :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (u v : Fin n),
      G.Adj u v → Disjoint (L u) (L v) →
        ∀ c, IsListColoringOf (G.deleteEdges {s(u, v)}) L c ↔ IsListColoringOf G L c) ∧
    (∀ (n : ℕ) (L : Fin n → Finset ℕ) (G G' : SimpleGraph (Fin n)),
      Relation.ReflTransGen (NStep L) G G' →
        ∀ c, IsListColoringOf G' L c ↔ IsListColoringOf G L c) ∧
    (∀ (n : ℕ) (L : Fin n → Finset ℕ) (G : SimpleGraph (Fin n)),
      Relation.ReflTransGen (NStep L) G (normGraph L G) ∧
      (∀ u v, (normGraph L G).Adj u v → ¬ Disjoint (L u) (L v)) ∧
      ∀ G', Relation.ReflTransGen (NStep L) G G' →
        (∀ u v, G'.Adj u v → ¬ Disjoint (L u) (L v)) → G' = normGraph L G) := by
  refine ⟨fun n G L u v huv hd c => step_iff G L u v huv hd c,
    fun n L G G' h c => rtg_iff L G G' h c, fun n L G => ⟨reach_norm L _ G rfl, ?_, ?_⟩⟩
  · intro u v h; exact ((normGraph_adj L G u v).mp h).2
  · intro G' hr hno
    have hi := reach_inv L G G' hr
    ext x y
    rw [normGraph_adj]
    constructor
    · intro h; exact ⟨hi.1 x y h, hno x y h⟩
    · rintro ⟨h1, h2⟩; exact hi.2 x y h1 h2
