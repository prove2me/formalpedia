-- Prove2me | solution 1 for Sublemma.Arxiv230305723.connected_split_graph_is_three_admissible
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T04:49:17.314458+00:00
-- url     : https://prove2.me/submissions/b3e72b0f-7abc-4fae-9446-5e0ccb747d15

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Connected split graphs are 3-admissible

Statement adapted from @JeremyDevs.
Source: https://arxiv.org/abs/2303.05723
-/


/-- `G` is a split graph: its vertices split into a clique `K` and an independent set `Kᶜ`. -/
def IsSplit {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y

/-- `G` is `t`-admissible: it has a spanning tree in which adjacent vertices of `G` are at
distance at most `t`. -/
def IsAdmissible {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ t

/-- Every connected split graph is 3-admissible. -/
theorem solution : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → IsSplit G → IsAdmissible G 3 := by
  classical
  intro V _ G hG hS
  have hS' : ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y := hS
  obtain ⟨K0, hK0, hI0⟩ := hS'
  have hex0 : ∃ K : Set V, ∃ r, r ∈ K ∧ G.IsClique K ∧
      ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y := by
    by_cases h : K0.Nonempty
    · obtain ⟨r, hr⟩ := h
      exact ⟨K0, r, hr, hK0, hI0⟩
    · have hK : K0 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      obtain ⟨v0⟩ := hG.nonempty
      refine ⟨{v0}, v0, rfl, ?_, ?_⟩
      · exact Set.pairwise_singleton _ _
      · intro x _ y _
        apply hI0 x _ y _
        · rw [hK]; simp
        · rw [hK]; simp
  obtain ⟨K, r, hr, hK, hI⟩ := hex0
  have : Nonempty V := ⟨r⟩
  have hnb : ∀ v, v ∉ K → ∃ w, w ∈ K ∧ G.Adj v w := by
    intro v hv
    have hne : v ≠ r := fun h => hv (h ▸ hr)
    obtain ⟨q⟩ := hG.preconnected v r
    cases q with
    | nil => exact absurd rfl hne
    | @cons _ w _ h _ =>
      refine ⟨w, ?_, h⟩
      by_contra hw
      exact hI v hv w hw h
  have hex : ∀ v, ∃ w, (v ∈ K → w = r) ∧ (v ∉ K → w ∈ K ∧ G.Adj v w) := by
    intro v
    by_cases hv : v ∈ K
    · exact ⟨r, fun _ => rfl, fun h => absurd hv h⟩
    · obtain ⟨w, hw⟩ := hnb v hv
      exact ⟨w, fun h => absurd h hv, fun _ => hw⟩
  choose p hp1 hp2 using hex
  let d : V → ℕ := fun v => if v = r then 0 else if v ∈ K then 1 else 2
  have hd : ∀ v, v ≠ r → d (p v) < d v := by
    intro v hv
    by_cases hvK : v ∈ K
    · have h0 : p v = r := hp1 v hvK
      have h1 : d (p v) = 0 := by simp [d, h0]
      have h2 : d v = 1 := by simp [d, hv, hvK]
      omega
    · have hpK := (hp2 v hvK).1
      have h2 : d (p v) ≤ 1 := by
        by_cases h : p v = r
        · simp [d, h]
        · simp [d, h, hpK]
      have h3 : d v = 2 := by simp [d, hv, hvK]
      omega
  have hpr : p r = r := hp1 r hr
  have hne : ∀ v, v ≠ r → v ≠ p v := by
    intro v hv h
    have := hd v hv
    rw [← h] at this
    exact lt_irrefl _ this
  let T : SimpleGraph V := SimpleGraph.fromRel (fun a b => p a = b)
  have hTadj : ∀ a b, T.Adj a b ↔ a ≠ b ∧ (p a = b ∨ p b = a) := fun a b => Iff.rfl
  have hTG : T ≤ G := by
    intro a b hab
    rw [hTadj] at hab
    obtain ⟨hne', h | h⟩ := hab
    · by_cases ha : a ∈ K
      · have hb0 : b = r := by rw [← h]; exact hp1 a ha
        have hb : b ∈ K := hb0 ▸ hr
        exact hK ha hb hne'
      · rw [← h]; exact (hp2 a ha).2
    · by_cases hb : b ∈ K
      · have ha0 : a = r := by rw [← h]; exact hp1 b hb
        have ha' : a ∈ K := ha0 ▸ hr
        exact hK ha' hb hne'
      · rw [← h]; exact (hp2 b hb).2.symm
  have hreach : ∀ n, ∀ v, d v = n → T.Reachable v r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · have hadj : T.Adj v (p v) := (hTadj _ _).2 ⟨hne v hvr, Or.inl rfl⟩
        have h2 : d (p v) < n := by rw [← hv]; exact hd v hvr
        have := ih (d (p v)) h2 (p v) rfl
        exact hadj.reachable.trans this
  have hconn : T.Connected :=
    ⟨fun a b => (hreach _ a rfl).trans (hreach _ b rfl).symm⟩
  have htree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    let f : {v // v ≠ r} → T.edgeSet := fun v =>
      ⟨s(v.1, p v.1), (SimpleGraph.mem_edgeSet T).2 ((hTadj _ _).2 ⟨hne v.1 v.2, Or.inl rfl⟩)⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
        have h' : s(v, p v) = s(w, p w) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have a1 := hd v hv
          have a2 := hd w hw
          have e1 : d v = d (p w) := by rw [h1]
          have e2 : d w = d (p v) := by rw [h2]
          omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have he' := he
          rw [SimpleGraph.mem_edgeSet, hTadj] at he'
          obtain ⟨hab, h | h⟩ := he'
          · have ha : a ≠ r := by
              intro har
              have hb0 : b = r := by rw [← h, har, hpr]
              exact hab (har.trans hb0.symm)
            refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
            show s(a, p a) = s(a, b)
            rw [h]
          · have hb : b ≠ r := by
              intro hbr
              have ha0 : a = r := by rw [← h, hbr, hpr]
              exact hab (ha0.trans hbr.symm)
            refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
            show s(b, p b) = s(a, b)
            rw [h]
            exact Sym2.eq_swap
    have hcard := Nat.card_congr (Equiv.ofBijective f hf)
    have h1 : Nat.card {v // v ≠ r} + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      have := Fintype.card_pos (α := V)
      omega
    omega
  have hwK : ∀ k ∈ K, ∃ w : T.Walk k r, w.length ≤ 1 := by
    intro k hk
    by_cases h : k = r
    · subst h
      exact ⟨.nil, by simp⟩
    · exact ⟨.cons ((hTadj _ _).2 ⟨h, Or.inl (hp1 k hk)⟩) .nil, by simp⟩
  have hwY : ∀ y, y ∉ K → ∃ w : T.Walk y r, w.length ≤ 2 := by
    intro y hy
    obtain ⟨hpK, _⟩ := hp2 y hy
    obtain ⟨w0, hw0⟩ := hwK _ hpK
    have hyr : y ≠ p y := fun h => hy (by rw [h]; exact hpK)
    exact ⟨.cons ((hTadj _ _).2 ⟨hyr, Or.inl rfl⟩) w0, by
      rw [SimpleGraph.Walk.length_cons]; omega⟩
  have key : ∀ a b : V, ∀ (wa : T.Walk a r) (wb : T.Walk b r),
      T.dist a b ≤ wa.length + wb.length := by
    intro a b wa wb
    calc T.dist a b ≤ (wa.append wb.reverse).length := SimpleGraph.dist_le _
      _ = _ := by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  refine ⟨T, hTG, htree, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · obtain ⟨w1, h1⟩ := hwK x hx
    obtain ⟨w2, h2⟩ := hwK y hy
    have := key x y w1 w2
    omega
  · obtain ⟨w1, h1⟩ := hwK x hx
    obtain ⟨w2, h2⟩ := hwY y hy
    have := key x y w1 w2
    omega
  · obtain ⟨w1, h1⟩ := hwY x hx
    obtain ⟨w2, h2⟩ := hwK y hy
    have := key x y w1 w2
    omega
  · exact absurd hxy (hI x hx y hy)

