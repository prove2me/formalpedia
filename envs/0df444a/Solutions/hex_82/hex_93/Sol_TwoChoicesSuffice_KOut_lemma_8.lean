-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T15:30:44.597317+00:00
-- url     : https://prove2.me/submissions/42dcdaf1-2a27-4be0-8410-b078f9ed1d30

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma mem_crossingEdges_iff {V : Type*} [Fintype V] (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ crossingEdges G H ↔ e ∈ G.edgeFinset ∧ ∀ u w : V, e = s(u, w) → ¬ H.Reachable u w := by
  unfold crossingEdges
  rw [Finset.mem_filter]

private lemma reachable_leader_8 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

private lemma leader_congr_8 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      (Finset.univ.filter fun x => H.Reachable v x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hux => h.symm.trans hux, fun hvx => h.trans hvx⟩
  simp_rw [hset]

private lemma rankKey_le_leader_8 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    rw [haeq]; rfl
  rwa [htop]

private lemma compLower_asymm_8 {V : Type*} [Fintype V] [LinearOrder V]
    {w : V → ℕ} {H : SimpleGraph V} {x v : V} (h : CompLower w H x v) :
    ¬ CompLower w H v x := lt_asymm h

private lemma dist_triangle_8 {V : Type*} {H' : SimpleGraph V} {a b c : V}
    (hab : H'.Reachable a b) (hbc : H'.Reachable b c) :
    H'.dist a c ≤ H'.dist a b + H'.dist b c := by
  obtain ⟨p₁, hp₁⟩ := hab.exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := hbc.exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p₁.append p₂)
  rw [SimpleGraph.Walk.length_append, hp₁, hp₂] at hle
  exact hle

private lemma dist_across_bridge_le {V : Type*} {H' : SimpleGraph V} {u v y : V}
    (hbridge : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v)
    (huy : (H'.deleteEdges {s(u, v)}).Reachable u y)
    {z : V} (p : H'.Walk z y) (hz : (H'.deleteEdges {s(u, v)}).Reachable v z) :
    H'.dist z v + 1 + H'.dist u y ≤ p.length := by
  induction p with
  | nil =>
    exfalso
    exact hbridge (huy.trans hz.symm)
  | @cons a b c hadj p' ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hz.symm hbridge
      · simp only [SimpleGraph.dist_self, zero_add, SimpleGraph.Walk.length_cons]
        have hle : H'.dist b c ≤ p'.length := SimpleGraph.dist_le p'
        omega
    · have hadj' : (H'.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, he⟩
      have hbz : (H'.deleteEdges {s(u, v)}).Reachable v b :=
        hz.trans (SimpleGraph.Adj.reachable hadj')
      have ih' := ih huy hbz
      have htri : H'.dist a v ≤ 1 + H'.dist b v := by
        have h1 : H'.dist a b ≤ 1 := by
          have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          simpa using this
        have h2 := dist_triangle_8 (SimpleGraph.Adj.reachable hadj)
          (hbz.mono (SimpleGraph.deleteEdges_le _)).symm
        omega
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma dist_across_bridge {V : Type*} {H' : SimpleGraph V} {u v x y : V}
    (huv : H'.Adj u v) (hbridge : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v)
    (huy : (H'.deleteEdges {s(u, v)}).Reachable u y)
    (hvx : (H'.deleteEdges {s(u, v)}).Reachable v x) :
    H'.dist x y = H'.dist x v + 1 + H'.dist u y := by
  have hreach_xy : H'.Reachable x y :=
    (hvx.mono (SimpleGraph.deleteEdges_le _)).symm.trans
      ((SimpleGraph.Adj.reachable huv.symm).trans (huy.mono (SimpleGraph.deleteEdges_le _)))
  obtain ⟨p, hp⟩ := hreach_xy.exists_walk_length_eq_dist
  have hle1 : H'.dist x v + 1 + H'.dist u y ≤ H'.dist x y := by
    rw [← hp]
    exact dist_across_bridge_le hbridge huy p hvx
  have hle2 : H'.dist x y ≤ H'.dist x v + 1 + H'.dist u y := by
    have h1 := dist_triangle_8 (hvx.mono (SimpleGraph.deleteEdges_le _)).symm
      ((SimpleGraph.Adj.reachable huv.symm).trans (huy.mono (SimpleGraph.deleteEdges_le _)))
    have h2 := dist_triangle_8 (SimpleGraph.Adj.reachable huv.symm)
      (huy.mono (SimpleGraph.deleteEdges_le _))
    have h3 : H'.dist v u ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
      simpa using this
    omega
  omega

private lemma support_at_dist_of_bridge {V : Type*} {H' : SimpleGraph V} {u v y : V}
    (huv : H'.Adj u v) (hbridge : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v)
    (huy : (H'.deleteEdges {s(u, v)}).Reachable u y)
    {z : V} (p : H'.Walk z y) (hz : (H'.deleteEdges {s(u, v)}).Reachable v z)
    (hp : p.length = H'.dist z y) :
    p.support[p.length - H'.dist v y]? = some v := by
  induction p with
  | nil =>
    exfalso; exact hbridge (huy.trans hz.symm)
  | @cons a b c hadj p' ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hz.symm hbridge
      · have hd : H'.dist a c = 1 + H'.dist b c := by
          have := dist_across_bridge huv hbridge huy hz
          simpa using this
        have hsub : (SimpleGraph.Walk.cons hadj p').length - H'.dist a c = 0 := by omega
        rw [hsub]
        simp
    · have hadj' : (H'.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, he⟩
      have hbz : (H'.deleteEdges {s(u, v)}).Reachable v b :=
        hz.trans (SimpleGraph.Adj.reachable hadj')
      have hp' : p'.length = H'.dist b c := by
        have h1 : H'.dist a b ≤ 1 := by
          have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          simpa using this
        have h2 := dist_triangle_8 (SimpleGraph.Adj.reachable hadj)
          ((hbz.mono (SimpleGraph.deleteEdges_le _)).symm.trans
            ((SimpleGraph.Adj.reachable huv.symm).trans (huy.mono (SimpleGraph.deleteEdges_le _))))
        have h3 : H'.dist b c ≤ p'.length := SimpleGraph.dist_le p'
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      have hd_vc : H'.dist v c = 1 + H'.dist u c := by
        have := dist_across_bridge huv hbridge huy (SimpleGraph.Reachable.refl v)
        simpa using this
      have hd_bc : H'.dist b c = H'.dist b v + 1 + H'.dist u c :=
        dist_across_bridge huv hbridge huy hbz
      have hdist_le : H'.dist v c ≤ p'.length := by omega
      have hsub : (SimpleGraph.Walk.cons hadj p').length - H'.dist v c =
          (p'.length - H'.dist v c) + 1 := by
        simp only [SimpleGraph.Walk.length_cons]; omega
      rw [hsub, SimpleGraph.Walk.support_cons, List.getElem?_cons_succ]
      exact ih huy hbz hp'

private lemma bridge_child_unique_of_dist {V : Type*} {H' : SimpleGraph V}
    {u v u' v' x y : V}
    (huv : H'.Adj u v) (hb1 : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v)
    (huy : (H'.deleteEdges {s(u, v)}).Reachable u y)
    (hvx : (H'.deleteEdges {s(u, v)}).Reachable v x)
    (huv' : H'.Adj u' v') (hb2 : ¬ (H'.deleteEdges {s(u', v')}).Reachable u' v')
    (hu'y : (H'.deleteEdges {s(u', v')}).Reachable u' y)
    (hv'x : (H'.deleteEdges {s(u', v')}).Reachable v' x)
    (heq : H'.dist v y = H'.dist v' y) :
    v = v' := by
  have hreach_xy : H'.Reachable x y :=
    (hvx.mono (SimpleGraph.deleteEdges_le _)).symm.trans
      ((SimpleGraph.Adj.reachable huv.symm).trans (huy.mono (SimpleGraph.deleteEdges_le _)))
  obtain ⟨p, hp⟩ := hreach_xy.exists_walk_length_eq_dist
  have h1 := support_at_dist_of_bridge huv hb1 huy p hvx hp
  have h2 := support_at_dist_of_bridge huv' hb2 hu'y p hv'x hp
  rw [← heq, h1] at h2
  exact Option.some.inj h2

private lemma walk_into_del {V : Type*} {H H' : SimpleGraph V} {u v : V}
    (h_into : ∀ a b, H.Reachable u a → H.Adj a b → (H'.deleteEdges {s(u, v)}).Adj a b)
    {z y : V} (q : H.Walk z y) (hz : H.Reachable u z) :
    ∃ q' : (H'.deleteEdges {s(u, v)}).Walk z y, q'.length = q.length := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hadj q' ih =>
    have hb : H.Reachable u b := hz.trans (SimpleGraph.Adj.reachable hadj)
    obtain ⟨q'', hlen⟩ := ih hb
    exact ⟨SimpleGraph.Walk.cons (h_into a b hz hadj) q'', by simp [hlen]⟩

private lemma shortest_u_side_no_bridge {V : Type*} {H' : SimpleGraph V} {u v y : V}
    (hbridge : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v)
    (huy : (H'.deleteEdges {s(u, v)}).Reachable u y)
    {z : V} (p : H'.Walk z y) (hz : (H'.deleteEdges {s(u, v)}).Reachable u z)
    (hp : p.length = H'.dist z y) :
    s(u, v) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    by_cases he : s(a, b) = s(u, v)
    · exfalso
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hle := dist_across_bridge_le hbridge huy p' (SimpleGraph.Reachable.refl b)
        simp only [SimpleGraph.dist_self, zero_add] at hle
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      · exact hbridge hz
    · have hadj' : (H'.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, he⟩
      have hbz : (H'.deleteEdges {s(u, v)}).Reachable u b :=
        hz.trans (SimpleGraph.Adj.reachable hadj')
      have hp' : p'.length = H'.dist b c := by
        have h1 : H'.dist a b ≤ 1 := by
          have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          simpa using this
        have h2 := dist_triangle_8 (SimpleGraph.Adj.reachable hadj)
          ((hbz.mono (SimpleGraph.deleteEdges_le _)).symm.trans (huy.mono (SimpleGraph.deleteEdges_le _)))
        have h3 : H'.dist b c ≤ p'.length := SimpleGraph.dist_le p'
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rintro (h | h)
      · exact he h.symm
      · exact ih huy hbz hp' h

private lemma dist_u_side_eq {V : Type*} {H H' : SimpleGraph V} {u v y : V}
    (hsub : H'.deleteEdges {s(u, v)} ≤ H) (hsep : ¬ H.Reachable u v)
    (huy_H : H.Reachable u y)
    (h_into_H' : ∀ a b, H.Reachable u a → H.Adj a b → (H'.deleteEdges {s(u, v)}).Adj a b) :
    H'.dist u y = H.dist u y := by
  have hbridge : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v :=
    fun hr => hsep (hr.mono hsub)
  obtain ⟨q, hq⟩ := huy_H.exists_walk_length_eq_dist
  obtain ⟨q_del, hq_del⟩ := walk_into_del h_into_H' q (SimpleGraph.Reachable.refl u)
  have huy_del : (H'.deleteEdges {s(u, v)}).Reachable u y := ⟨q_del⟩
  have hle1 : H'.dist u y ≤ H.dist u y := by
    rw [← hq, ← hq_del]
    simpa using SimpleGraph.dist_le (q_del.mapLe (SimpleGraph.deleteEdges_le _))
  have hle2 : H.dist u y ≤ H'.dist u y := by
    obtain ⟨p, hp⟩ := (huy_del.mono (SimpleGraph.deleteEdges_le _)).exists_walk_length_eq_dist
    have hno := shortest_u_side_no_bridge hbridge huy_del p (SimpleGraph.Reachable.refl u) hp
    have hlen : ∀ {a b : V} (r : H'.Walk a b) (hr : ∀ e ∈ r.edges, e ∉ ({s(u, v)} : Set (Sym2 V))),
        (r.toDeleteEdges {s(u, v)} hr).length = r.length :=
      fun r _ => SimpleGraph.Walk.length_transfer r _
    have hle := SimpleGraph.dist_le
      ((p.toDeleteEdges {s(u, v)} (fun e he heq => hno (heq ▸ he))).mapLe hsub)
    rw [SimpleGraph.Walk.length_mapLe, hlen] at hle
    omega
  omega

private lemma mem_support_of_mem_edges_8 {V : Type*} {H' : SimpleGraph V}
    {x y z : V} (q : H'.Walk x y) {e : Sym2 V} (he : e ∈ q.edges) (hz : z ∈ e) :
    z ∈ q.support := by
  induction q with
  | nil => simp at he
  | @cons a b c hadj q' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact SimpleGraph.Walk.start_mem_support _
      · rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih he')

private lemma bridge_first_edge_unique {V : Type*} {H' : SimpleGraph V} {u₁ u₂ v y : V}
    (huv₁ : H'.Adj u₁ v) (hb₁ : ¬ (H'.deleteEdges {s(u₁, v)}).Reachable u₁ v)
    (hu₁y : (H'.deleteEdges {s(u₁, v)}).Reachable u₁ y)
    (huv₂ : H'.Adj u₂ v) (hb₂ : ¬ (H'.deleteEdges {s(u₂, v)}).Reachable u₂ v)
    (hu₂y : (H'.deleteEdges {s(u₂, v)}).Reachable u₂ y) :
    u₁ = u₂ := by
  have hreach : H'.Reachable v y :=
    (SimpleGraph.Adj.reachable huv₁.symm).trans (hu₁y.mono (SimpleGraph.deleteEdges_le _))
  obtain ⟨p⟩ := hreach
  have hp1 : ∀ {z : V} (q : H'.Walk z y),
      (H'.deleteEdges {s(u₁, v)}).Reachable v z →
      s(u₁, v) ∈ q.edges := by
    intro z q hz
    by_contra hmem
    apply hb₁
    have hzy : (H'.deleteEdges {s(u₁, v)}).Reachable z y :=
      ⟨q.toDeleteEdges {s(u₁, v)} (fun e he heq => hmem (heq ▸ he))⟩
    exact hu₁y.trans (hzy.symm.trans hz.symm)
  have hnodup := p.bypass_isPath.support_nodup
  cases hq_eq : p.bypass with
  | nil =>
    exfalso; exact hb₁ hu₁y
  | @cons _ b _ hadj q' =>
    rw [hq_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have hno_v : v ∉ q'.support := hnodup.1
    have hmem1 : s(u₁, v) ∈ (SimpleGraph.Walk.cons hadj q').edges :=
      hp1 _ (SimpleGraph.Reachable.refl v)
    have hmem2 : s(u₂, v) ∈ (SimpleGraph.Walk.cons hadj q').edges := by
      by_contra hmem
      apply hb₂
      have hvy : (H'.deleteEdges {s(u₂, v)}).Reachable v y :=
        ⟨(SimpleGraph.Walk.cons hadj q').toDeleteEdges {s(u₂, v)}
          (fun e he heq => hmem (heq ▸ he))⟩
      exact hu₂y.trans hvy.symm
    have hnot1 : s(u₁, v) ∉ q'.edges := fun hmem =>
      hno_v (mem_support_of_mem_edges_8 q' hmem (Sym2.mem_mk_right u₁ v))
    have hnot2 : s(u₂, v) ∉ q'.edges := fun hmem =>
      hno_v (mem_support_of_mem_edges_8 q' hmem (Sym2.mem_mk_right u₂ v))
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · rcases hmem2 with h2 | h2
      · have h12 : s(v, b) = s(u₁, v) := h1.symm
        have h22 : s(v, b) = s(u₂, v) := h2.symm
        rcases Sym2.eq_iff.1 h12 with ⟨hvu, _⟩ | ⟨_, hbu1⟩
        · exact absurd hvu huv₁.ne.symm
        · rcases Sym2.eq_iff.1 h22 with ⟨hvu2, _⟩ | ⟨_, hbu2⟩
          · exact absurd hvu2 huv₂.ne.symm
          · exact hbu1.symm.trans hbu2
      · exact absurd h2 hnot2
    · exact absurd h1 hnot1

private lemma del_reach_or_of_reach {V : Type*} {H' : SimpleGraph V} {u v z : V}
    (h : H'.Reachable u z) :
    (H'.deleteEdges {s(u, v)}).Reachable u z ∨ (H'.deleteEdges {s(u, v)}).Reachable v z := by
  have hgen : ∀ {a b : V} (q : H'.Walk a b),
      (H'.deleteEdges {s(u, v)}).Reachable a b ∨
        ((H'.deleteEdges {s(u, v)}).Reachable u b ∨ (H'.deleteEdges {s(u, v)}).Reachable v b) := by
    intro a b q
    induction q with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y w hadj q' ih =>
      rcases ih with hdel | hor
      · by_cases he : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr hdel)
          · exact Or.inr (Or.inl hdel)
        · have hadj' : (H'.deleteEdges {s(u, v)}).Adj x y := by
            rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, he⟩
          exact Or.inl ((SimpleGraph.Adj.reachable hadj').trans hdel)
      · exact Or.inr hor
  obtain ⟨q⟩ := h
  rcases hgen q with h1 | h2
  · exact Or.inl h1
  · exact h2

private lemma reachable_of_mem_support_8 {V : Type*} {H' : SimpleGraph V}
    {x y z : V} (q : H'.Walk x y) (hz : z ∈ q.support) : H'.Reachable x z := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj q' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable hadj).trans (ih hz')

private lemma del_reach_of_not_reach {V : Type*} {H' : SimpleGraph V} {u v w₀ z : V}
    (hnot : ¬ H'.Reachable v w₀) (h : H'.Reachable w₀ z) :
    (H'.deleteEdges {s(u, v)}).Reachable w₀ z := by
  obtain ⟨q⟩ := h
  refine ⟨q.toDeleteEdges {s(u, v)} (fun e he heq => ?_)⟩
  have hv_in : v ∈ q.support := mem_support_of_mem_edges_8 q he (heq ▸ Sym2.mem_mk_right u v)
  have hrv : H'.Reachable w₀ v := reachable_of_mem_support_8 q hv_in
  exact hnot hrv.symm

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (j : ℕ) :
    2 * kOutExpect G 2 (fun σ => (depthCrossing G (prefixGraph G σ 2) j : ℝ)) ≤
      (Fintype.card V : ℝ) +
        kOutExpect G 2 (fun σ => (depthCrossing G (prefixGraph G σ 2) (j + 1) : ℝ)) := by
  by_cases hV : IsEmpty V
  · have hzero : ∀ (H : SimpleGraph V) (d : ℕ), depthCrossing G H d = 0 := by
      intro H d
      simp only [depthCrossing, ownedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro e _ ⟨u, _⟩
      exact hV.elim u
    simp [kOutExpect, hzero]
  have : Nonempty V := not_isEmpty_iff.1 hV
  set w : V → ℕ := fun x => G.degree x
  let FwdSet (σ : V → Fin 2 → V) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ 2)).filter fun e =>
      ∃ u v : V, e = s(u, v) ∧ CompLower w (prefixGraph G σ 2) v u ∧
        depth w (prefixGraph G σ 2) u = j ∧ True
  let Fwd : Finset (Σ _ : V → Fin 2 → V, Sym2 V × Fin 2) :=
    (outcomes G 2).sigma fun σ => FwdSet σ ×ˢ (Finset.univ : Finset (Fin 2))
  have hFwd_card : Fwd.card =
      2 * ∑ σ ∈ outcomes G 2, depthCrossing G (prefixGraph G σ 2) j := by
    rw [Finset.card_sigma]
    have hterm : ∀ σ ∈ outcomes G 2,
        (FwdSet σ ×ˢ (Finset.univ : Finset (Fin 2))).card =
          2 * depthCrossing G (prefixGraph G σ 2) j := by
      intro σ _
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      apply congr_arg (2 * ·)
      unfold depthCrossing ownedCount
      refine Finset.card_bij (fun e _ => e) ?_ ?_ ?_
      · intro e he
        simp only [FwdSet, Finset.mem_filter] at he ⊢
        exact ⟨he.1, by simpa [w] using he.2⟩
      · intro _ _ _ _ h; exact h
      · intro e he
        simp only [FwdSet, Finset.mem_filter] at he ⊢
        exact ⟨e, ⟨he.1, by simpa [w] using he.2⟩, rfl⟩
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  let Img1 (σ' : V → Fin 2 → V) : Finset (V × Fin 2 × V) :=
    Finset.univ.filter fun t =>
      let v := t.1; let p := t.2.1; let w₀ := t.2.2
      let H' := prefixGraph G σ' 2
      let u := σ' v p
      H'.Adj u v ∧
      ¬ (H'.deleteEdges {s(u, v)}).Reachable u v ∧
      (H'.deleteEdges {s(u, v)}).Reachable u (leader w H' v) ∧
      depth w H' v = j + 1 ∧
      σ' v (1 - p) ≠ u ∧
      (H'.deleteEdges {s(u, v)}).Reachable v w₀
  let Img2 (σ' : V → Fin 2 → V) : Finset (V × Fin 2 × V) :=
    Finset.univ.filter fun t =>
      let v := t.1; let p := t.2.1; let w₀ := t.2.2
      let H' := prefixGraph G σ' 2
      let u := σ' v p
      H'.Adj u v ∧
      ¬ (H'.deleteEdges {s(u, v)}).Reachable u v ∧
      (H'.deleteEdges {s(u, v)}).Reachable u (leader w H' v) ∧
      depth w H' v = j + 1 ∧
      σ' v (1 - p) ≠ u ∧
      G.Adj v w₀ ∧ ¬ H'.Reachable v w₀ ∧ CompLower w H' w₀ v
  have hImg1_le : ∀ σ' ∈ outcomes G 2, (Img1 σ').card ≤ Fintype.card V := by
    intro σ' _
    rw [← Finset.card_univ (α := V)]
    refine Finset.card_le_card_of_injOn (fun t => t.2.2) (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨v₁, p₁, w₀₁⟩ ht₁ ⟨v₂, p₂, w₀₂⟩ ht₂ heq
    dsimp only at heq
    subst heq
    simp only [Img1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases ht₁ with ⟨huv₁, hb₁, huy₁, hd₁, hneq₁, hvw₁⟩
    rcases ht₂ with ⟨huv₂, hb₂, huy₂, hd₂, hneq₂, hvw₂⟩
    set H' := prefixGraph G σ' 2
    have hlead : leader w H' v₁ = leader w H' v₂ := by
      have hr₁ : H'.Reachable v₁ w₀₁ := hvw₁.mono (SimpleGraph.deleteEdges_le _)
      have hr₂ : H'.Reachable v₂ w₀₁ := hvw₂.mono (SimpleGraph.deleteEdges_le _)
      exact leader_congr_8 w H' (hr₁.trans hr₂.symm)
    have hv_eq : v₁ = v₂ := by
      refine bridge_child_unique_of_dist huv₁ hb₁ huy₁ hvw₁ huv₂ hb₂
        (hlead ▸ huy₂) hvw₂ ?_
      have hd1' : H'.dist v₁ (leader w H' v₁) = j + 1 := hd₁
      have hd2' : H'.dist v₂ (leader w H' v₁) = j + 1 := by rw [hlead]; exact hd₂
      omega
    subst hv_eq
    have hu_eq : σ' v₁ p₁ = σ' v₁ p₂ :=
      bridge_first_edge_unique huv₁ hb₁ huy₁ huv₂ hb₂ (hlead ▸ huy₂)
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      have h1p : 1 - p₁ = p₂ := by fin_cases p₁ <;> fin_cases p₂ <;> simp_all
      exact hneq₁ (h1p ▸ hu_eq.symm)
    subst hp_eq
    rfl
  have hImg2_le : ∀ σ' ∈ outcomes G 2,
      (Img2 σ').card ≤ depthCrossing G (prefixGraph G σ' 2) (j + 1) := by
    intro σ' _
    unfold depthCrossing ownedCount
    refine Finset.card_le_card_of_injOn (fun t => s(t.1, t.2.2)) ?_ ?_
    · rintro ⟨v, p, w₀⟩ ht
      simp only [Img2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨_, _, _, hd, _, hadj, hnot, hcl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, mem_crossingEdges_iff, SimpleGraph.mem_edgeFinset]
      refine ⟨⟨hadj, ?_⟩, v, w₀, rfl, hcl, hd, trivial⟩
      intro a b hab
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot
      · exact fun hr => hnot hr.symm
    · rintro ⟨v₁, p₁, w₀₁⟩ ht₁ ⟨v₂, p₂, w₀₂⟩ ht₂ heq
      dsimp only at heq
      simp only [Img2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases ht₁ with ⟨huv₁, hb₁, huy₁, _, hneq₁, _, _, hcl₁⟩
      rcases ht₂ with ⟨huv₂, hb₂, huy₂, _, hneq₂, _, _, hcl₂⟩
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hu_eq : σ' v₁ p₁ = σ' v₁ p₂ :=
          bridge_first_edge_unique huv₁ hb₁ huy₁ huv₂ hb₂ huy₂
        have hp_eq : p₁ = p₂ := by
          by_contra hne
          have h1p : 1 - p₁ = p₂ := by fin_cases p₁ <;> fin_cases p₂ <;> simp_all
          exact hneq₁ (h1p ▸ hu_eq.symm)
        subst hp_eq
        rfl
      · exact absurd hcl₂ (compLower_asymm_8 hcl₁)
  -- Now map `Fwd` injectively into `(outcomes G 2).sigma (fun σ' => Img1 σ' ∪ Img2 σ')`!
  let Target : Finset (Σ _ : V → Fin 2 → V, V × Fin 2 × V) :=
    (outcomes G 2).sigma fun σ' => Img1 σ' ∪ Img2 σ'
  have hTarget_le : Target.card ≤
      (outcomes G 2).card * Fintype.card V +
        ∑ σ' ∈ outcomes G 2, depthCrossing G (prefixGraph G σ' 2) (j + 1) := by
    rw [Finset.card_sigma]
    calc ∑ σ' ∈ outcomes G 2, (Img1 σ' ∪ Img2 σ').card
        ≤ ∑ σ' ∈ outcomes G 2, ((Img1 σ').card + (Img2 σ').card) :=
          Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
      _ = (∑ σ' ∈ outcomes G 2, (Img1 σ').card) + (∑ σ' ∈ outcomes G 2, (Img2 σ').card) :=
          Finset.sum_add_distrib
      _ ≤ (outcomes G 2).card * Fintype.card V +
            ∑ σ' ∈ outcomes G 2, depthCrossing G (prefixGraph G σ' 2) (j + 1) := by
          gcongr with σ' hσ' σ' hσ'
          · calc ∑ σ' ∈ outcomes G 2, (Img1 σ').card
                ≤ ∑ _σ' ∈ outcomes G 2, Fintype.card V := Finset.sum_le_sum hImg1_le
              _ = (outcomes G 2).card * Fintype.card V := by
                  rw [Finset.sum_const, smul_eq_mul]
          · exact hImg2_le σ' hσ'
  have hFwd_le : Fwd.card ≤ Target.card := by
    -- Define the forward map using `Classical.choose` on the existential in `FwdSet`
    let getUV : ∀ {σ e}, e ∈ FwdSet σ → {p : V × V //
        e = s(p.1, p.2) ∧ CompLower w (prefixGraph G σ 2) p.2 p.1 ∧
          depth w (prefixGraph G σ 2) p.1 = j ∧ True} :=
      fun he =>
        let h := (Finset.mem_filter.1 he).2
        ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
          Classical.choose_spec (Classical.choose_spec h)⟩
    refine Finset.card_le_card_of_injOn
      (fun x =>
        if hx : x ∈ Fwd then
          let σ := x.1
          let e := x.2.1
          let p := x.2.2
          have he : e ∈ FwdSet σ := (Finset.mem_product.1 (Finset.mem_sigma.1 hx).2).1
          let u := (getUV he).1.1
          let v := (getUV he).1.2
          ⟨Function.update σ v (Function.update (σ v) p u), (v, p, σ v p)⟩
        else ⟨x.1, (Classical.arbitrary V, 0, Classical.arbitrary V)⟩) ?_ ?_
    · intro ⟨σ, e, p⟩ hx
      dsimp only
      rw [dif_pos (Finset.mem_coe.1 hx)]
      have hσ : σ ∈ outcomes G 2 := (Finset.mem_sigma.1 hx).1
      have he : e ∈ FwdSet σ := (Finset.mem_product.1 (Finset.mem_sigma.1 hx).2).1
      set H := prefixGraph G σ 2
      set u := (getUV he).1.1
      set v := (getUV he).1.2
      obtain ⟨he_eq, hcl, hdepth, _⟩ := (getUV he).2
      have hcross : e ∈ crossingEdges G H := (Finset.mem_filter.1 he).1
      have hcross' := (mem_crossingEdges_iff G H e).1 hcross
      have hadj_G : G.Adj u v := by
        have hmem := hcross'.1
        rw [he_eq, SimpleGraph.mem_edgeFinset] at hmem
        exact hmem
      have hsep : ¬ H.Reachable u v := hcross'.2 u v he_eq
      have hne_cs : (Finset.univ.filter (G.Adj v)).Nonempty :=
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj_G.symm⟩⟩
      have hcs_v : choiceSet G v = Finset.univ.filter (G.Adj v) := by
        unfold choiceSet; rw [if_pos hne_cs]
      have hu_cs : u ∈ choiceSet G v := by
        rw [hcs_v]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj_G.symm⟩
      set σ' := Function.update σ v (Function.update (σ v) p u)
      set H' := prefixGraph G σ' 2
      have hσ' : σ' ∈ outcomes G 2 := by
        simp only [outcomes, Fintype.mem_piFinset] at hσ ⊢
        intro x q
        by_cases hxv : x = v
        · subst hxv
          dsimp only [σ']
          rw [Function.update_self]
          by_cases hqp : q = p
          · subst hqp; simpa using hu_cs
          · rw [Function.update_of_ne hqp]; exact hσ v q
        · dsimp only [σ']
          rw [Function.update_of_ne hxv]; exact hσ x q
      have hsub : H'.deleteEdges {s(u, v)} ≤ H := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rcases hab with ⟨⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
        · by_cases hav : a = v ∧ i = p
          · exfalso
            rcases hav with ⟨rfl, rfl⟩
            have hb_eq : b = u := by
              rw [← heq]
              simp [σ']
            subst hb_eq
            exact hne_e (Sym2.eq_swap)
          · refine ⟨hadjG, Or.inl ⟨i, hi, ?_⟩⟩
            by_cases ha : a = v
            · subst ha
              have hip : i ≠ p := fun h => hav ⟨rfl, h⟩
              simpa [σ', Function.update_of_ne hip] using heq
            · simpa [σ', Function.update_of_ne ha] using heq
        · by_cases hbv : b = v ∧ i = p
          · exfalso
            rcases hbv with ⟨rfl, rfl⟩
            have ha_eq : a = u := by
              rw [← heq]
              simp [σ']
            subst ha_eq
            exact hne_e rfl
          · refine ⟨hadjG, Or.inr ⟨i, hi, ?_⟩⟩
            by_cases hb : b = v
            · subst hb
              have hip : i ≠ p := fun h => hbv ⟨rfl, h⟩
              simpa [σ', Function.update_of_ne hip] using heq
            · simpa [σ', Function.update_of_ne hb] using heq
      have huv' : H'.Adj u v := by
        refine ⟨hadj_G, Or.inr ⟨p, p.isLt, ?_⟩⟩
        simp [σ']
      have hb' : ¬ (H'.deleteEdges {s(u, v)}).Reachable u v :=
        fun hr => hsep (hr.mono hsub)
      have h_into : ∀ a b, H.Reachable u a → H.Adj a b → (H'.deleteEdges {s(u, v)}).Adj a b := by
        intro a b ha hab
        have hb : H.Reachable u b := ha.trans (SimpleGraph.Adj.reachable hab)
        have hav : a ≠ v := fun h => hsep (h ▸ ha)
        have hbv : b ≠ v := fun h => hsep (h ▸ hb)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨?_, ?_⟩
        · rcases hab with ⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
          · exact ⟨hadjG, Or.inl ⟨i, hi, by simpa [σ', Function.update_of_ne hav] using heq⟩⟩
          · exact ⟨hadjG, Or.inr ⟨i, hi, by simpa [σ', Function.update_of_ne hbv] using heq⟩⟩
        · intro he_ab
          rcases Sym2.eq_iff.1 he_ab with ⟨_, hbv'⟩ | ⟨hav', _⟩
          · exact hbv hbv'
          · exact hav hav'
      have hreach_del_u : ∀ y, H.Reachable u y → (H'.deleteEdges {s(u, v)}).Reachable u y := by
        intro y hy
        obtain ⟨q⟩ := hy
        obtain ⟨q', _⟩ := walk_into_del h_into q (SimpleGraph.Reachable.refl u)
        exact ⟨q'⟩
      have hlead_eq : leader w H' u = leader w H u := by
        have h1 : rankKey w (leader w H u) ≤ rankKey w (leader w H' u) := by
          apply rankKey_le_leader_8
          exact (hreach_del_u _ (reachable_leader_8 w H u)).mono (SimpleGraph.deleteEdges_le _)
        have h2 : rankKey w (leader w H' u) ≤ rankKey w (leader w H u) := by
          have hr' := reachable_leader_8 w H' u
          rcases del_reach_or_of_reach hr' with h_u | h_v
          · exact rankKey_le_leader_8 w H (h_u.mono hsub)
          · have hv_H : H.Reachable v (leader w H' u) := h_v.mono hsub
            have hle_v := rankKey_le_leader_8 w H hv_H
            exact le_of_lt (lt_of_le_of_lt hle_v hcl)
        exact congr_arg (fun x => (ofLex x).2) (le_antisymm h2 h1)
      have hlead_v : leader w H' v = leader w H u := by
        rw [← hlead_eq]
        exact leader_congr_8 w H' (SimpleGraph.Adj.reachable huv'.symm)
      have huy' : (H'.deleteEdges {s(u, v)}).Reachable u (leader w H' v) := by
        rw [hlead_v]
        exact hreach_del_u _ (reachable_leader_8 w H u)
      have hdepth_v : depth w H' v = j + 1 := by
        unfold depth
        rw [hlead_v, dist_across_bridge huv' hb' (hlead_v ▸ huy') (SimpleGraph.Reachable.refl v),
          SimpleGraph.dist_self, zero_add]
        have hdu : H'.dist u (leader w H u) = H.dist u (leader w H u) :=
          dist_u_side_eq hsub hsep (reachable_leader_8 w H u) h_into
        have hdu' : H.dist u (leader w H u) = j := hdepth
        omega
      have hneq' : σ' v (1 - p) ≠ σ' v p := by
        have h1p : 1 - p ≠ p := by fin_cases p <;> decide
        have heq1 : σ' v (1 - p) = σ v (1 - p) := by
          simp [σ', Function.update_of_ne h1p]
        have heq2 : σ' v p = u := by simp [σ']
        rw [heq1, heq2]
        intro hbad
        apply hsep
        refine SimpleGraph.Adj.reachable ⟨hadj_G, Or.inr ⟨1 - p, (1 - p).isLt, hbad⟩⟩
      have hw0_adj : G.Adj v (σ v p) := by
        simp only [outcomes, Fintype.mem_piFinset] at hσ
        have hw0_cs := hσ v p
        rw [hcs_v] at hw0_cs
        exact (Finset.mem_filter.1 hw0_cs).2
      have hσ'vp : σ' v p = u := by simp [σ']
      simp only [Target, Finset.mem_coe, Finset.mem_sigma, Finset.mem_union]
      refine ⟨hσ', ?_⟩
      by_cases hcase : (H'.deleteEdges {s(u, v)}).Reachable v (σ v p)
      · left
        simp only [Img1, Finset.mem_filter, Finset.mem_univ, true_and, hσ'vp]
        exact ⟨huv', hb', huy', hdepth_v, hσ'vp ▸ hneq', hcase⟩
      · right
        have hnot_reach : ¬ H'.Reachable v (σ v p) := by
          intro hr
          rcases del_reach_or_of_reach (huv'.reachable.trans hr) with h_u | h_v
          · have huw_H : H.Reachable u (σ v p) := h_u.mono hsub
            have hvw_H : H.Adj v (σ v p) := ⟨hw0_adj, Or.inl ⟨p, p.isLt, rfl⟩⟩
            exact hsep (huw_H.trans (SimpleGraph.Adj.reachable hvw_H.symm))
          · exact hcase h_v
        have hcl' : CompLower w H' (σ v p) v := by
          unfold CompLower
          rw [hlead_v]
          have hr_w0 := reachable_leader_8 w H' (σ v p)
          have hdel_w0 := del_reach_of_not_reach (u := u) hnot_reach hr_w0
          have hH_w0 : H.Reachable (σ v p) (leader w H' (σ v p)) := hdel_w0.mono hsub
          have hvw_H : H.Adj v (σ v p) := ⟨hw0_adj, Or.inl ⟨p, p.isLt, rfl⟩⟩
          have hv_H := (SimpleGraph.Adj.reachable hvw_H).trans hH_w0
          exact lt_of_le_of_lt (rankKey_le_leader_8 w H hv_H) hcl
        simp only [Img2, Finset.mem_filter, Finset.mem_univ, true_and, hσ'vp]
        exact ⟨huv', hb', huy', hdepth_v, hσ'vp ▸ hneq', hw0_adj, hnot_reach, hcl'⟩
    · rintro ⟨σ₁, e₁, p₁⟩ hx₁ ⟨σ₂, e₂, p₂⟩ hx₂ heq
      dsimp only at heq
      rw [dif_pos (Finset.mem_coe.1 hx₁), dif_pos (Finset.mem_coe.1 hx₂)] at heq
      have he1 : e₁ ∈ FwdSet σ₁ := (Finset.mem_product.1 (Finset.mem_sigma.1 hx₁).2).1
      have he2 : e₂ ∈ FwdSet σ₂ := (Finset.mem_product.1 (Finset.mem_sigma.1 hx₂).2).1
      set u₁ := (getUV he1).1.1; set v₁ := (getUV he1).1.2
      set u₂ := (getUV he2).1.1; set v₂ := (getUV he2).1.2
      have hσ'_eq : Function.update σ₁ v₁ (Function.update (σ₁ v₁) p₁ u₁) =
          Function.update σ₂ v₂ (Function.update (σ₂ v₂) p₂ u₂) := by
        exact congr_arg Sigma.fst heq
      have hsnd := Sigma.ext_iff.1 heq |>.2
      -- Actually, `heq` has `(Function.update ..., (v₁, p₁, σ₁ v₁ p₁)) = (Function.update ..., (v₂, p₂, σ₂ v₂ p₂))`
      have hvp : (v₁, p₁, σ₁ v₁ p₁) = (v₂, p₂, σ₂ v₂ p₂) := eq_of_heq hsnd
      rcases Prod.ext_iff.1 hvp with ⟨hv_eq, hvp2⟩
      rcases Prod.ext_iff.1 hvp2 with ⟨hp_eq, hw0_eq⟩
      dsimp only at hv_eq hp_eq hw0_eq
      have h_inv : ∀ (σ : V → Fin 2 → V) (v : V) (p : Fin 2) (u : V),
          Function.update (Function.update σ v (Function.update (σ v) p u)) v
            (Function.update (Function.update (σ v) p u) p (σ v p)) = σ := by
        intro σ v p u
        funext x q
        by_cases hx : x = v
        · subst hx
          by_cases hq : q = p
          · subst hq; simp
          · simp
        · simp [hx]
      have hσ_eq : σ₁ = σ₂ := by
        calc σ₁ = Function.update (Function.update σ₁ v₁ (Function.update (σ₁ v₁) p₁ u₁)) v₁
                    (Function.update (Function.update (σ₁ v₁) p₁ u₁) p₁ (σ₁ v₁ p₁)) :=
                  (h_inv σ₁ v₁ p₁ u₁).symm
          _ = Function.update (Function.update σ₂ v₂ (Function.update (σ₂ v₂) p₂ u₂)) v₂
                (Function.update (Function.update (σ₂ v₂) p₂ u₂) p₂ (σ₂ v₂ p₂)) := by
              rw [hv_eq, hp_eq] at hσ'_eq hw0_eq ⊢
              have hinner : Function.update (σ₁ v₂) p₂ u₁ = Function.update (σ₂ v₂) p₂ u₂ := by
                have := congr_fun hσ'_eq v₂
                simpa using this
              rw [hσ'_eq, hinner, hw0_eq]
          _ = σ₂ := h_inv σ₂ v₂ p₂ u₂
      subst hσ_eq
      have hu_eq : u₁ = u₂ := by
        have h := congr_fun (congr_fun hσ'_eq v₂) p₂
        simpa [hv_eq, hp_eq] using h
      have he_eq : e₁ = e₂ := by
        rw [(getUV he1).2.1, (getUV he2).2.1]
        dsimp only [u₁, v₁, u₂, v₂] at hu_eq hv_eq
        rw [hu_eq, hv_eq]
      rw [hp_eq, he_eq]
  have hnat : 2 * ∑ σ ∈ outcomes G 2, depthCrossing G (prefixGraph G σ 2) j ≤
      (outcomes G 2).card * Fintype.card V +
        ∑ σ' ∈ outcomes G 2, depthCrossing G (prefixGraph G σ' 2) (j + 1) := by
    rw [← hFwd_card]
    exact le_trans hFwd_le hTarget_le
  have hreal : (2 : ℝ) * ∑ σ ∈ outcomes G 2, (depthCrossing G (prefixGraph G σ 2) j : ℝ) ≤
      ((outcomes G 2).card : ℝ) * (Fintype.card V : ℝ) +
        ∑ σ' ∈ outcomes G 2, (depthCrossing G (prefixGraph G σ' 2) (j + 1) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((outcomes G 2).card : ℝ) :=
    Nat.cast_pos.2 (outcomes_nonempty G 2).card_pos
  unfold kOutExpect
  rw [← mul_div_assoc, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith
