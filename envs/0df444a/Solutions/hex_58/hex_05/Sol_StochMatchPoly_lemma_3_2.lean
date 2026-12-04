-- Prove2me | solution 1 for StochMatchPoly.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:01:51.04273+00:00
-- url     : https://prove2.me/submissions/a3ba1a0c-b378-432d-be91-a31b6127c63f

import Mathlib
import Definitions.hex_5d.hex_48.Def_StochMatchPoly_mu
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover

section
open Classical

namespace StochMatchPoly.Dev.A32

open StochMatchPoly

variable {V : Type*} [Fintype V]

lemma mem_covered (M : Finset (Sym2 V)) (v : V) : v ∈ covered M ↔ ∃ e ∈ M, v ∈ e := by
  simp [covered]

/-- The matching which agrees with `B` inside `C` and with `A` outside. -/
noncomputable def swp (A B : Finset (Sym2 V)) (C : Set V) : Finset (Sym2 V) :=
  A.filter (fun e => ∀ v ∈ e, v ∉ C) ∪ B.filter (fun e => ∀ v ∈ e, v ∈ C)

def Closed (A : Finset (Sym2 V)) (C : Set V) : Prop :=
  ∀ e ∈ A, (∀ v ∈ e, v ∈ C) ∨ (∀ v ∈ e, v ∉ C)

lemma swp_matching {A B : Finset (Sym2 V)} {C : Set V} (hA : IsMatchingSet A)
    (hB : IsMatchingSet B) : IsMatchingSet (swp A B C) := by
  constructor
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact hA.1 e (Finset.mem_filter.1 h).1
    · exact hB.1 e (Finset.mem_filter.1 h).1
  · intro e he f hf v hve hvf
    rcases Finset.mem_union.1 he with h | h <;> rcases Finset.mem_union.1 hf with h' | h' <;>
      rw [Finset.mem_filter] at h h'
    · exact hA.2 e h.1 f h'.1 v hve hvf
    · exact absurd (h'.2 v hvf) (h.2 v hve)
    · exact absurd (h.2 v hve) (h'.2 v hvf)
    · exact hB.2 e h.1 f h'.1 v hve hvf

lemma swp_covered {A B : Finset (Sym2 V)} {C : Set V} (hA : Closed A C) (hB : Closed B C) :
    covered (swp A B C) =
      (covered A).filter (fun v => v ∉ C) ∪ (covered B).filter (fun v => v ∈ C) := by
  ext v
  simp only [swp, mem_covered, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨e, h | h, hv⟩
    · exact Or.inl ⟨⟨e, h.1, hv⟩, h.2 v hv⟩
    · exact Or.inr ⟨⟨e, h.1, hv⟩, h.2 v hv⟩
  · rintro (⟨⟨e, he, hv⟩, hC⟩ | ⟨⟨e, he, hv⟩, hC⟩)
    · refine ⟨e, Or.inl ⟨he, ?_⟩, hv⟩
      rcases hA e he with h | h
      · exact absurd (h v hv) hC
      · exact h
    · refine ⟨e, Or.inr ⟨he, ?_⟩, hv⟩
      rcases hB e he with h | h
      · exact h
      · exact absurd hC (h v hv)

lemma sum_split (w : V → ℝ) (A B : Finset V) (C : Set V) :
    ∑ v ∈ A.filter (fun v => v ∉ C) ∪ B.filter (fun v => v ∈ C), w v =
      ∑ v ∈ A.filter (fun v => v ∉ C), w v + ∑ v ∈ B.filter (fun v => v ∈ C), w v := by
  apply Finset.sum_union
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

set_option maxHeartbeats 1000000 in
lemma core (E : Finset (Sym2 V)) (w : V → ℝ) (hw : IsGeneric w) (i : V)
    (L L' : Finset (Sym2 V)) (hL : L ⊆ E) (hL' : L' ⊆ E) (hL'i : ∀ e ∈ L', i ∉ e)
    (mL : IsMatchingSet L) (mL' : IsMatchingSet L')
    (opt : ∀ N ⊆ E, IsMatchingSet N → coverScore w N ≤ coverScore w L)
    (opt' : ∀ N ⊆ E, (∀ e ∈ N, i ∉ e) → IsMatchingSet N → coverScore w N ≤ coverScore w L') :
    (covered L' = covered L ∨ ∃ j, j ≠ i ∧ covered L' = symmDiff (covered L) {i, j}) ∧
      (covered L' ≠ covered L → i ∈ covered L) := by
  set H : SimpleGraph V := SimpleGraph.fromEdgeSet (↑(L ∪ L')) with hH
  have adj : ∀ a b, H.Adj a b ↔ (s(a, b) ∈ L ∨ s(a, b) ∈ L') := by
    intro a b
    rw [hH, SimpleGraph.fromEdgeSet_adj]
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun hab => ?_⟩
      rcases h with h | h
      · exact mL.1 _ h (by simpa using hab)
      · exact mL'.1 _ h (by simpa using hab)
  have iT' : i ∉ covered L' := by
    rw [mem_covered]
    rintro ⟨e, he, hi⟩
    exact hL'i e he hi
  -- vertices outside the component of `i` do not change
  have outside : ∀ x, ¬ H.Reachable i x → (x ∈ covered L ↔ x ∈ covered L') := by
    intro x hx
    obtain ⟨C, hC⟩ : ∃ C : Set V, C = {y | H.Reachable x y} := ⟨_, rfl⟩
    have memC : ∀ y, y ∈ C ↔ H.Reachable x y := fun y => by rw [hC]; rfl
    have hiC : i ∉ C := fun h => hx ((memC _).1 h).symm
    have closed : ∀ A : Finset (Sym2 V), (∀ a b, s(a, b) ∈ A → H.Adj a b) → Closed A C := by
      intro A hA e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab := hA a b he
        by_cases ha : a ∈ C
        · left
          intro v hv
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact ha
          · exact (memC _).2 (SimpleGraph.Reachable.trans ((memC _).1 ha) hab.reachable)
        · right
          intro v hv hvC
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact ha hvC
          · exact ha ((memC _).2 (SimpleGraph.Reachable.trans ((memC _).1 hvC) hab.symm.reachable))
    have c1 : Closed L C := closed L fun a b h => (adj a b).2 (Or.inl h)
    have c2 : Closed L' C := closed L' fun a b h => (adj a b).2 (Or.inr h)
    have h1 := opt (swp L L' C) (by
      intro e he
      rcases Finset.mem_union.1 he with h | h
      · exact hL (Finset.mem_filter.1 h).1
      · exact hL' (Finset.mem_filter.1 h).1) (swp_matching mL mL')
    have h2 := opt' (swp L' L C) (by
      intro e he
      rcases Finset.mem_union.1 he with h | h
      · exact hL' (Finset.mem_filter.1 h).1
      · exact hL (Finset.mem_filter.1 h).1) (by
      intro e he hie
      rcases Finset.mem_union.1 he with h | h
      · exact hL'i e (Finset.mem_filter.1 h).1 hie
      · exact hiC ((Finset.mem_filter.1 h).2 i hie)) (swp_matching mL' mL)
    unfold coverScore at h1 h2
    rw [swp_covered c1 c2, sum_split] at h1
    rw [swp_covered c2 c1, sum_split] at h2
    rw [← Finset.sum_filter_add_sum_filter_not (covered L) (fun v => v ∈ C) w] at h1
    rw [← Finset.sum_filter_add_sum_filter_not (covered L') (fun v => v ∈ C) w] at h2
    have heq : (covered L).filter (fun v => v ∈ C) = (covered L').filter (fun v => v ∈ C) := by
      by_contra hne
      exact hw _ _ hne (by linarith)
    have hxC : x ∈ C := (memC x).2 (SimpleGraph.Reachable.refl x)
    have := Finset.ext_iff.1 heq x
    simpa [Finset.mem_filter, hxC] using this
  -- degrees
  have nb : ∀ (A : Finset (Sym2 V)), IsMatchingSet A → ∀ x a b, s(x, a) ∈ A → s(x, b) ∈ A →
      a = b := by
    intro A mA x a b ha hb
    have := mA.2 _ ha _ hb x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.1 this
  have nbcard : ∀ (A : Finset (Sym2 V)), IsMatchingSet A → ∀ x,
      (Finset.univ.filter fun a => s(x, a) ∈ A).card ≤ 1 := by
    intro A mA x
    rw [Finset.card_le_one]
    intro a ha b hb
    exact nb A mA x a b (by simpa using ha) (by simpa using hb)
  have nbzero : ∀ (A : Finset (Sym2 V)) (x : V), x ∉ covered A →
      (Finset.univ.filter fun a => s(x, a) ∈ A) = ∅ := by
    intro A x hx
    rw [Finset.filter_eq_empty_iff]
    intro a _ ha
    exact hx ((mem_covered _ _).2 ⟨_, ha, Sym2.mem_mk_left _ _⟩)
  have nsub : ∀ x, H.neighborFinset x ⊆
      (Finset.univ.filter fun a => s(x, a) ∈ L) ∪ (Finset.univ.filter fun a => s(x, a) ∈ L') := by
    intro x a ha
    rw [SimpleGraph.mem_neighborFinset, adj] at ha
    simpa using ha
  have deg_le : ∀ x, H.degree x ≤
      (Finset.univ.filter fun a => s(x, a) ∈ L).card +
        (Finset.univ.filter fun a => s(x, a) ∈ L').card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card (nsub x)).trans (Finset.card_union_le _ _)
  have deg2 : ∀ x, H.degree x ≤ 2 := by
    intro x
    have := deg_le x
    have := nbcard L mL x
    have := nbcard L' mL' x
    omega
  have degD : ∀ x, ¬ (x ∈ covered L ↔ x ∈ covered L') → H.degree x ≤ 1 := by
    intro x hx
    have h := deg_le x
    by_cases h1 : x ∈ covered L
    · have h2 : x ∉ covered L' := fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩
      rw [nbzero L' x h2] at h
      have := nbcard L mL x
      simp only [Finset.card_empty] at h
      omega
    · rw [nbzero L x h1] at h
      have := nbcard L' mL' x
      simp only [Finset.card_empty] at h
      omega
  have degi : H.degree i ≤ 1 := by
    have h := deg_le i
    rw [nbzero L' i iT'] at h
    have := nbcard L mL i
    simp only [Finset.card_empty] at h
    omega
  -- the component of `i`
  set c := H.connectedComponentMk i with hc
  have mem_c : ∀ x, x ∈ c.supp ↔ H.Reachable i x := by
    intro x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hc, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  set K := c.toSimpleGraph with hK
  have degK : ∀ x : c.supp, K.degree x = H.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl }
    · exact y.2
    · have : H.Adj x.1 y.1 := y.2
      exact (mem_c _).2 (((mem_c _).1 x.2).trans this.reachable)
    · exact y.2
  have conn : K.Connected := c.connected_toSimpleGraph
  have two : ∀ S : Finset c.supp, (∀ x ∈ S, K.degree x ≤ 1) → S.card ≤ 2 := by
    intro S hS
    have h1 := conn.card_vert_le_card_edgeSet_add_one
    have h2 : ∑ x : c.supp, K.degree x = 2 * K.edgeFinset.card := by
      convert K.sum_degrees_eq_twice_card_edges
      exact Iff.rfl
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
    have h3 : ∑ x : c.supp, (K.degree x + if x ∈ S then 1 else 0) ≤ ∑ _x : c.supp, 2 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · have := hS x h; omega
      · have := deg2 x.1; rw [← degK] at this; omega
    rw [Finset.sum_add_distrib, h2, Finset.sum_ite_mem, Finset.univ_inter] at h3
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h3
    have e : Fintype.card c = Fintype.card c.supp := Fintype.card_congr (Equiv.refl _)
    omega
  have two' : ∀ x y z : V, H.Reachable i x → H.Reachable i y → H.Reachable i z →
      H.degree x ≤ 1 → H.degree y ≤ 1 → H.degree z ≤ 1 → x ≠ y → x ≠ z → y ≠ z → False := by
    intro x y z rx ry rz dx dy dz nxy nxz nyz
    have := two {⟨x, (mem_c _).2 rx⟩, ⟨y, (mem_c _).2 ry⟩, ⟨z, (mem_c _).2 rz⟩} (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> rw [degK] <;> assumption)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    · simpa using nyz
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨nxy, nxz⟩
  by_cases hsame : covered L' = covered L
  · exact ⟨Or.inl hsame, fun h => absurd hsame h⟩
  have iT : i ∈ covered L := by
    by_contra hiT
    apply hsame
    have hdeg : ∀ a, ¬ H.Adj i a := by
      intro a ha
      rcases (adj _ _).1 ha with h | h
      · exact hiT ((mem_covered _ _).2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
      · exact hL'i _ h (Sym2.mem_mk_left _ _)
    ext x
    by_cases hx : H.Reachable i x
    · have : x = i := by
        obtain ⟨p⟩ := hx
        cases p with
        | nil => rfl
        | cons h _ => exact absurd h (hdeg _)
      subst this
      exact ⟨fun h => absurd h iT', fun h => absurd h hiT⟩
    · exact (outside x hx).symm
  refine ⟨Or.inr ?_, fun _ => iT⟩
  -- a second changed vertex
  have exy : ∃ y, y ≠ i ∧ H.Reachable i y ∧ ¬ (y ∈ covered L ↔ y ∈ covered L') := by
    obtain ⟨e, he, hie⟩ := (mem_covered _ _).1 iT
    obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 hie
    have hik : H.Adj i k := (adj _ _).2 (Or.inl he)
    have hi1 : H.degree i = 1 := by
      have : 0 < H.degree i := (H.degree_pos_iff_exists_adj i).2 ⟨k, hik⟩
      omega
    have hodd : Odd (K.degree ⟨i, (mem_c _).2 (SimpleGraph.Reachable.refl i)⟩) := by
      rw [degK]; simp [hi1]
    obtain ⟨⟨y, hy⟩, hyne, hyodd⟩ := K.exists_ne_odd_degree_of_exists_odd_degree _ hodd
    have hyi : y ≠ i := fun h => hyne (Subtype.ext h)
    rw [degK] at hyodd
    have hy1 : H.degree y = 1 := by
      have := deg2 y
      rcases hyodd with ⟨m, hm⟩
      change H.degree y = 2 * m + 1 at hm
      omega
    have ry : H.Reachable i y := (mem_c _).1 hy
    refine ⟨y, hyi, ry, fun hiff => ?_⟩
    obtain ⟨z, hyz, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hy1
    have cov : ∀ A : Finset (Sym2 V), (∀ a b, s(a, b) ∈ A → H.Adj a b) → y ∈ covered A →
        s(y, z) ∈ A := by
      intro A hA hyA
      obtain ⟨e, he, hye⟩ := (mem_covered _ _).1 hyA
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hye
      rwa [huniq a (hA _ _ he)] at he
    have c1 : y ∈ covered L → s(y, z) ∈ L := cov L fun a b h => (adj a b).2 (Or.inl h)
    have c2 : y ∈ covered L' → s(y, z) ∈ L' := cov L' fun a b h => (adj a b).2 (Or.inr h)
    have both : s(y, z) ∈ L ∧ s(y, z) ∈ L' := by
      rcases (adj _ _).1 hyz with h | h
      · have hyL : y ∈ covered L := (mem_covered _ _).2 ⟨_, h, Sym2.mem_mk_left _ _⟩
        exact ⟨h, c2 (hiff.1 hyL)⟩
      · have hyL : y ∈ covered L' := (mem_covered _ _).2 ⟨_, h, Sym2.mem_mk_left _ _⟩
        exact ⟨c1 (hiff.2 hyL), h⟩
    have zadj : ∀ a, H.Adj z a → a = y := by
      intro a ha
      rcases (adj _ _).1 ha with h | h
      · exact nb L mL z a y h (by rw [Sym2.eq_swap]; exact both.1)
      · exact nb L' mL' z a y h (by rw [Sym2.eq_swap]; exact both.2)
    have walk : ∀ (a b : V) (p : H.Walk a b), (a = y ∨ a = z) → (b = y ∨ b = z) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        intro ha
        apply ih
        rcases ha with rfl | rfl
        · exact Or.inr (huniq _ h)
        · exact Or.inl (zadj _ h)
    obtain ⟨p⟩ := ry.symm
    rcases walk _ _ p (Or.inl rfl) with h | h
    · exact hyi h.symm
    · apply iT'
      rw [h]
      exact (mem_covered _ _).2 ⟨_, both.2, Sym2.mem_mk_right _ _⟩
  obtain ⟨y, hyi, ry, hyD⟩ := exy
  refine ⟨y, hyi, ?_⟩
  have iD : ¬ (i ∈ covered L ↔ i ∈ covered L') := fun h => iT' (h.1 iT)
  have key : ∀ x, ¬ (x ∈ covered L ↔ x ∈ covered L') ↔ (x = i ∨ x = y) := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      rw [not_or] at hcon
      have rx : H.Reachable i x := by
        by_contra h
        exact hx (outside x h)
      exact two' i y x (SimpleGraph.Reachable.refl i) ry rx degi (degD y hyD) (degD x hx)
        (Ne.symm hyi) (Ne.symm hcon.1) (Ne.symm hcon.2)
    · rintro (rfl | rfl)
      exacts [iD, hyD]
  ext x
  rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, ← key x]
  tauto

lemma deleted_edge (G : SimpleGraph V) (i : V) (e : Sym2 V) :
    e ∈ (G.deleteIncidenceSet i).edgeFinset ↔ e ∈ G.edgeFinset ∧ i ∉ e := by
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteIncidenceSet,
    Set.mem_diff, SimpleGraph.incidenceSet]
  simp only [Set.mem_setOf_eq]
  tauto

lemma part1 (G : SimpleGraph V) (w : V → ℝ) (i : V) (T T' : Finset V) (hw : IsGeneric w)
    (h : IsOptCovered G.edgeFinset w T)
    (h' : IsOptCovered (G.deleteIncidenceSet i).edgeFinset w T') :
    (T' = T ∨ ∃ j, j ≠ i ∧ T' = symmDiff T {i, j}) ∧ (T' ≠ T → i ∈ T) := by
  obtain ⟨L, hL, mL, rfl, opt⟩ := h
  obtain ⟨L', hL', mL', rfl, opt'⟩ := h'
  refine core G.edgeFinset w hw i L L' hL (fun e he => ((deleted_edge G i e).1 (hL' he)).1)
    (fun e he => ((deleted_edge G i e).1 (hL' he)).2) mL mL' opt ?_
  intro N hN hNi mN
  exact opt' N (fun e he => (deleted_edge G i e).2 ⟨hN he, hNi e he⟩) mN

lemma exists_opt (E : Finset (Sym2 V)) (w : V → ℝ) : ∃ T, IsOptCovered E w T := by
  have hne : (E.powerset.filter IsMatchingSet).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, by simp [IsMatchingSet]⟩⟩
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image _ (coverScore w) hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hL
  exact ⟨covered L, L, hL.1, hL.2, rfl, fun L' h1 h2 =>
    hmax L' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩)⟩

lemma part2 (G G' : SimpleGraph V) (w w' : V → ℝ) (i : V) (T T' : Finset V)
    (hadj : ∀ u v, u ≠ i → v ≠ i → (G.Adj u v ↔ G'.Adj u v)) (hww : ∀ v, v ≠ i → w v = w' v)
    (hw : IsGeneric w) (hw' : IsGeneric w')
    (h : IsOptCovered G.edgeFinset w T) (h' : IsOptCovered G'.edgeFinset w' T') :
    (symmDiff T T').card ≤ 2 ∧ (T ≠ T' → i ∈ T ∨ i ∈ T') := by
  have hdel : G.deleteIncidenceSet i = G'.deleteIncidenceSet i := by
    ext a b
    simp only [SimpleGraph.deleteIncidenceSet_adj]
    constructor
    · rintro ⟨h, ha, hb⟩; exact ⟨(hadj a b ha hb).1 h, ha, hb⟩
    · rintro ⟨h, ha, hb⟩; exact ⟨(hadj a b ha hb).2 h, ha, hb⟩
  obtain ⟨U, hU⟩ := exists_opt (G.deleteIncidenceSet i).edgeFinset w
  have hU' : IsOptCovered (G'.deleteIncidenceSet i).edgeFinset w' U := by
    obtain ⟨L, hL, mL, hc, opt⟩ := hU
    have sc : ∀ N ⊆ (G.deleteIncidenceSet i).edgeFinset, coverScore w N = coverScore w' N := by
      intro N hN
      refine Finset.sum_congr rfl fun v hv => hww v ?_
      rintro rfl
      obtain ⟨e, he, hie⟩ := (mem_covered _ _).1 hv
      exact ((deleted_edge G v e).1 (hN he)).2 hie
    have hE : (G.deleteIncidenceSet i).edgeFinset = (G'.deleteIncidenceSet i).edgeFinset := by
      ext e; simp [hdel]
    refine ⟨L, hE ▸ hL, mL, hc, fun N hN mN => ?_⟩
    rw [← hE] at hN
    rw [← sc N hN, ← sc L hL]
    exact opt N hN mN
  have a := part1 G w i T U hw h hU
  have b := part1 G' w' i T' U hw' h' hU'
  have inv : ∀ X : Finset V, (U = X ∨ ∃ j, j ≠ i ∧ U = symmDiff X {i, j}) →
      (X = U ∨ ∃ j, j ≠ i ∧ X = symmDiff U {i, j}) := by
    rintro X (h | ⟨j, hj, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, by rw [h, symmDiff_symmDiff_cancel_right]⟩
  have pair : ∀ j, (symmDiff U (symmDiff U ({i, j} : Finset V))).card ≤ 2 := by
    intro j
    rw [symmDiff_symmDiff_cancel_left]
    exact Finset.card_le_two
  constructor
  · rcases inv T a.1 with h1 | ⟨j, hj, h1⟩ <;> rcases inv T' b.1 with h2 | ⟨k, hk, h2⟩
    · simp [h1, h2]
    · rw [h1, h2]; exact pair k
    · rw [h1, h2, symmDiff_comm]; exact pair j
    · have hsub : symmDiff T T' ⊆ {j, k} := by
        intro x hx
        rw [h1, h2] at hx
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        by_cases hxj : x = j
        · exact Or.inl hxj
        by_cases hxk : x = k
        · exact Or.inr hxk
        exfalso
        simp only [hxj, hxk, or_false] at hx
        tauto
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · intro hne
    by_contra hcon
    rw [not_or] at hcon
    have e1 : U = T := by
      by_contra h; exact hcon.1 (a.2 h)
    have e2 : U = T' := by
      by_contra h; exact hcon.2 (b.2 h)
    exact hne (e1.symm.trans e2)

end StochMatchPoly.Dev.A32

namespace StochMatchPoly

theorem chk_lemma_3_2 {V : Type*} [Fintype V] :
    (∀ (G : SimpleGraph V) (w : V → ℝ) (i : V) (T T' : Finset V), IsGeneric w →
      IsOptCovered G.edgeFinset w T → IsOptCovered (G.deleteIncidenceSet i).edgeFinset w T' →
      (T' = T ∨ ∃ j, j ≠ i ∧ T' = symmDiff T {i, j}) ∧ (T' ≠ T → i ∈ T)) ∧
    (∀ (G G' : SimpleGraph V) (w w' : V → ℝ) (i : V) (T T' : Finset V),
      (∀ u v, u ≠ i → v ≠ i → (G.Adj u v ↔ G'.Adj u v)) → (∀ v, v ≠ i → w v = w' v) →
      IsGeneric w → IsGeneric w' →
      IsOptCovered G.edgeFinset w T → IsOptCovered G'.edgeFinset w' T' →
      (symmDiff T T').card ≤ 2 ∧ (T ≠ T' → i ∈ T ∨ i ∈ T')) :=
  ⟨fun G w i T T' => Dev.A32.part1 G w i T T',
    fun G G' w w' i T T' => Dev.A32.part2 G G' w w' i T T'⟩

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_lemma_3_2 := @StochMatchPoly.chk_lemma_3_2
