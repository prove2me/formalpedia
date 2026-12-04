-- Prove2me | solution 1 for ChenPairedDomination.Interval.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:55:19.736485+00:00
-- url     : https://prove2.me/submissions/b13de6b7-a920-453f-87b4-2eb19028c393

import Mathlib
import Definitions.hex_3c.hex_1f.Def_ChenPairedDomination_Interval_PrefixData
import Definitions.hex_c7.hex_fe.Def_ChenPairedDomination_Interval_MPDI
import Theorems.hex_57.hex_02.Thm_ChenPairedDomination_Interval_observation_5
import Theorems.hex_49.hex_2b.Thm_ChenPairedDomination_Interval_lemma_7
import Theorems.hex_f4.hex_e6.Thm_ChenPairedDomination_Interval_lemma_8
import Theorems.hex_6c.hex_3e.Thm_ChenPairedDomination_Interval_lemma_9

open ChenPairedDomination.Interval

namespace PDIProof

/-! ## Program facts -/

theorem getElem!_set!_bool {α : Type} [Inhabited α] (a : Array α) (v w : ℕ) (b : α) (h : v < a.size) :
    (a.set! w b)[v]! = if w = v then b else a[v]! := by
  simp [Array.set!, getElem!_pos, h, Array.getElem_setIfInBounds]

theorem scanFirst_spec (i : ℕ) : ∀ (l : List ℕ) (best : ℕ),
    (scanFirst i l best).1 ≤ best ∧
    ((scanFirst i l best).1 = best ∨ ((scanFirst i l best).1 ∈ l ∧ (scanFirst i l best).1 < i)) ∧
    (∀ k ∈ l, k < i → (scanFirst i l best).1 ≤ k) ∧
    (scanFirst i l best).2 ≤ 6 * l.length + 1
  | [], best => by simp [scanFirst]
  | k :: ks, best => by
    simp only [scanFirst, List.length_cons, List.mem_cons]
    by_cases hk : k < i
    · simp only [hk, if_true]
      obtain ⟨h1, h2, h3, h4⟩ := scanFirst_spec i ks (min best k)
      generalize scanFirst i ks (min best k) = r at *
      have hm1 := min_le_left best k
      have hm2 := min_le_right best k
      refine ⟨by omega, ?_, ?_, by split_ifs <;> omega⟩
      · rcases h2 with h2 | h2
        · rcases min_choice best k with hm | hm
          · left; omega
          · right; refine ⟨Or.inl (by omega), by omega⟩
        · right; exact ⟨Or.inr h2.1, h2.2⟩
      · rintro m (rfl | hm) hmi
        · omega
        · exact h3 m hm hmi
    · simp only [hk, if_false]
      obtain ⟨h1, h2, h3, h4⟩ := scanFirst_spec i ks best
      generalize scanFirst i ks best = r at *
      refine ⟨h1, ?_, ?_, by omega⟩
      · rcases h2 with h2 | h2
        · left; exact h2
        · right; exact ⟨Or.inr h2.1, h2.2⟩
      · rintro m (rfl | hm) hmi
        · exact absurd hmi hk
        · exact h3 m hm hmi

theorem markNeighbors_spec : ∀ (l : List ℕ) (s : MPDIState),
    (markNeighbors l s).dominated.size = s.dominated.size ∧
    (markNeighbors l s).selected = s.selected ∧
    (markNeighbors l s).cost = s.cost + 4 * l.length + 1 ∧
    ∀ v < s.dominated.size, ((markNeighbors l s).dominated[v]! = true ↔
      v ∈ l ∨ s.dominated[v]! = true)
  | [], s => by simp [markNeighbors]
  | w :: ws, s => by
    obtain ⟨h1, h2, h3, h4⟩ := markNeighbors_spec ws
      { s with dominated := s.dominated.set! w true, cost := s.cost + 4 }
    simp only [markNeighbors]
    refine ⟨by rw [h1]; simp, h2, by rw [h3, List.length_cons]; ring, ?_⟩
    intro v hv
    rw [h4 v (by simpa using hv)]
    simp only [getElem!_set!_bool _ _ _ _ hv, List.mem_cons]
    by_cases h : w = v
    · subst h; simp
    · simp only [h, if_false]; constructor
      · rintro (h' | h') <;> tauto
      · rintro ((rfl | h') | h') <;> tauto

theorem markClosed_spec (rows : Array (List ℕ)) (w : ℕ) (s : MPDIState) :
    (markClosed rows w s).dominated.size = s.dominated.size ∧
    (markClosed rows w s).selected = s.selected ∧
    (markClosed rows w s).cost = s.cost + 4 * (rows[w]!).length + 3 ∧
    ∀ v < s.dominated.size, ((markClosed rows w s).dominated[v]! = true ↔
      v = w ∨ v ∈ rows[w]! ∨ s.dominated[v]! = true) := by
  obtain ⟨h1, h2, h3, h4⟩ := markNeighbors_spec rows[w]!
      { s with dominated := s.dominated.set! w true, cost := s.cost + 2 }
  simp only [markClosed]
  refine ⟨by rw [h1]; simp, h2, by rw [h3]; ring, ?_⟩
  intro v hv
  rw [h4 v (by simpa using hv)]
  simp only [getElem!_set!_bool _ _ _ _ hv]
  by_cases h : w = v
  · subst h; simp
  · simp only [h, if_false]; constructor
    · rintro (h' | h') <;> tauto
    · rintro (rfl | h' | h') <;> tauto

theorem selectPair_spec (a b : ℕ) (s : MPDIState) :
    (selectPair a b s).dominated = s.dominated ∧
    (selectPair a b s).selected.size = s.selected.size ∧
    (selectPair a b s).cost = s.cost + 2 ∧
    ∀ v < s.selected.size, ((selectPair a b s).selected[v]! = true ↔
      v = a ∨ v = b ∨ s.selected[v]! = true) := by
  refine ⟨rfl, by simp [selectPair], rfl, ?_⟩
  intro v hv
  simp only [selectPair]
  rw [getElem!_set!_bool _ _ _ _ (by simpa using hv), getElem!_set!_bool _ _ _ _ hv]
  by_cases h1 : b = v
  · subst h1; simp
  · by_cases h2 : a = v
    · subst h2; simp
    · simp only [h1, h2, if_false]
      constructor
      · intro h; exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact absurd h.symm h2
        · exact absurd h.symm h1
        · exact h

theorem prepareAux_spec (rows : Array (List ℕ)) : ∀ (r : ℕ) (f : Array ℕ),
    (prepareAux rows r f).1.size = f.size ∧
    (∀ v < r, v < f.size → (prepareAux rows r f).1[v]! = (scanFirst v rows[v]! v).1) ∧
    (prepareAux rows r f).2 ≤ ∑ v ∈ Finset.range r, (6 * (rows[v]!).length + 6) + 1
  | 0, f => by simp [prepareAux]
  | r + 1, f => by
    obtain ⟨h1, h2, h3⟩ := prepareAux_spec rows r f
    have h4 := (scanFirst_spec r rows[r]! r).2.2.2
    simp only [prepareAux]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro v hv hvf
      rw [getElem!_set!_bool _ _ _ _ (by rw [h1]; exact hvf)]
      by_cases h : r = v
      · subst h; simp
      · simp only [h, if_false]; exact h2 v (by omega) hvf
    · rw [Finset.sum_range_succ]; omega

theorem collectSelected_spec (sel : Array Bool) : ∀ (r : ℕ) (acc : List ℕ),
    (∀ v, v ∈ (collectSelected sel r acc).1 ↔ v ∈ acc ∨ (v < r ∧ sel[v]! = true)) ∧
    (collectSelected sel r acc).2 ≤ 5 * r + 1
  | 0, acc => by simp [collectSelected]
  | r + 1, acc => by
    obtain ⟨h1, h2⟩ := collectSelected_spec sel r (if sel[r]! then r :: acc else acc)
    simp only [collectSelected]
    by_cases hs : sel[r]! = true
    · simp only [hs, if_true] at h1 h2 ⊢
      refine ⟨fun v => ?_, by omega⟩
      rw [h1]; simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> [exact Or.inr ⟨by omega, hs⟩; exact Or.inl h; exact Or.inr ⟨by omega, h.2⟩]
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl (Or.inr h)
        · by_cases hv : v = r
          · exact Or.inl (Or.inl hv)
          · exact Or.inr ⟨by omega, h'⟩
    · simp only [hs, if_false, Bool.false_eq_true] at h1 h2 ⊢
      refine ⟨fun v => ?_, by omega⟩
      rw [h1]
      constructor
      · rintro (h | h) <;> [exact Or.inl h; exact Or.inr ⟨by omega, h.2⟩]
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · by_cases hv : v = r
          · subst hv; exact absurd h' hs
          · exact Or.inr ⟨by omega, h'⟩

/-! ## Graph facts -/

theorem find?_pairwise {α : Type} {r : α → α → Prop} {p : α → Bool} {l : List α}
    (hl : l.Pairwise r) {a : α} (h : l.find? p = some a) :
    p a = true ∧ ∀ b ∈ l, p b = true → b = a ∨ r a b := by
  obtain ⟨hpa, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 h
  refine ⟨hpa, fun b hb hpb => ?_⟩
  rw [List.pairwise_append] at hl
  rcases List.mem_append.1 hb with hb | hb
  · have := has b hb; simp [hpb] at this
  · rcases List.mem_cons.1 hb with rfl | hb
    · left; rfl
    · right; exact (List.pairwise_cons.1 hl.2.1).1 b hb

section Graph
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem firstNeighbor_spec (i : Fin n) :
    firstNeighbor G i ≤ i ∧
    (firstNeighbor G i = i ∨ (firstNeighbor G i < i ∧ G.Adj (firstNeighbor G i) i)) ∧
    ∀ k : Fin n, k < i → G.Adj k i → firstNeighbor G i ≤ k := by
  have key : ∀ p : Fin n → Bool, (∀ k, p k = true ↔ (k < i ∧ G.Adj k i)) →
      ((List.finRange n).filter p).headD i ≤ i ∧
      (((List.finRange n).filter p).headD i = i ∨
        (((List.finRange n).filter p).headD i < i ∧
          G.Adj (((List.finRange n).filter p).headD i) i)) ∧
      ∀ k : Fin n, k < i → G.Adj k i → ((List.finRange n).filter p).headD i ≤ k := by
    intro p hp
    rw [List.headD_eq_head?_getD, List.head?_filter]
    cases h : (List.finRange n).find? p with
    | none =>
      rw [List.find?_eq_none] at h
      refine ⟨le_rfl, Or.inl rfl, fun k hk hadj => ?_⟩
      exact absurd ((hp k).2 ⟨hk, hadj⟩) (by simpa using h k (List.mem_finRange k))
    | some a =>
      obtain ⟨hpa, hmin⟩ := find?_pairwise (List.pairwise_lt_finRange n) h
      obtain ⟨ha1, ha2⟩ := (hp a).1 hpa
      refine ⟨le_of_lt ha1, Or.inr ⟨ha1, ha2⟩, fun k hk hadj => ?_⟩
      rcases hmin k (List.mem_finRange k) ((hp k).2 ⟨hk, hadj⟩) with h' | h'
      · exact le_of_eq h'.symm
      · exact le_of_lt h'
  unfold firstNeighbor
  exact key _ (fun k => by simp)

theorem lastNonneighbor_spec (j : Fin n) :
    (∀ l, lastNonneighbor G j = some l →
      l < j ∧ ¬ G.Adj l j ∧ ∀ m : Fin n, m < j → ¬ G.Adj m j → m ≤ l) ∧
    (lastNonneighbor G j = none → ∀ m : Fin n, m < j → G.Adj m j) := by
  have key : ∀ p : Fin n → Bool, (∀ k, p k = true ↔ (k < j ∧ ¬ G.Adj k j)) →
      (∀ l, (List.finRange n).reverse.find? p = some l →
        l < j ∧ ¬ G.Adj l j ∧ ∀ m : Fin n, m < j → ¬ G.Adj m j → m ≤ l) ∧
      ((List.finRange n).reverse.find? p = none → ∀ m : Fin n, m < j → G.Adj m j) := by
    intro p hp
    refine ⟨fun l h => ?_, fun h m hm => ?_⟩
    · have hpw : (List.finRange n).reverse.Pairwise (fun a b => b < a) :=
        List.pairwise_reverse.2 (List.pairwise_lt_finRange n)
      obtain ⟨hpl, hmax⟩ := find?_pairwise hpw h
      obtain ⟨hl1, hl2⟩ := (hp l).1 hpl
      refine ⟨hl1, hl2, fun m hm hadj => ?_⟩
      rcases hmax m (by simp) ((hp m).2 ⟨hm, hadj⟩) with h' | h'
      · exact le_of_eq h'
      · exact le_of_lt h'
    · rw [List.find?_eq_none] at h
      by_contra hadj
      exact absurd ((hp m).2 ⟨hm, hadj⟩) (by simpa using h m (by simp))
  unfold lastNonneighbor
  exact key _ (fun k => by simp)

theorem exists_earlier_adj (R : OrderedRepresentation G) (hconn : G.Connected)
    (i : Fin n) (hi : 0 < i.val) : ∃ k : Fin n, k < i ∧ G.Adj k i := by
  by_contra hno
  push_neg at hno
  have hcross : ∀ a b : Fin n, a < i → i ≤ b → ¬ G.Adj a b := by
    intro a b ha hb hadj
    have hab : a ≠ b := G.ne_of_adj hadj
    obtain ⟨x, ⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ := (R.represents a b hab).1 hadj
    have h1 : R.left a ≤ R.left i := R.ordered (le_of_lt ha)
    have h2 : R.left i ≤ R.left b := R.ordered hb
    have hai : G.Adj a i := (R.represents a i (ne_of_lt ha)).2
      ⟨R.left i, ⟨h1, by linarith⟩, ⟨le_rfl, R.nonempty i⟩⟩
    exact hno a ha hai
  obtain ⟨p⟩ := hconn.preconnected ⟨0, by omega⟩ i
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v : Fin n | v < i}
    (by show (⟨0, _⟩ : Fin n) < i; exact Fin.mk_lt_of_lt_val hi) (by simp)
  exact hcross _ _ hd1 (not_lt.1 hd2) d.adj

theorem firstNeighbor_lt (R : OrderedRepresentation G) (hconn : G.Connected)
    (i : Fin n) (hi : 0 < i.val) : firstNeighbor G i < i := by
  obtain ⟨k, hk, hadj⟩ := exists_earlier_adj R hconn i hi
  exact lt_of_le_of_lt ((firstNeighbor_spec i).2.2 k hk hadj) hk

theorem eq_zero_of_firstNeighbor_eq (R : OrderedRepresentation G) (hconn : G.Connected)
    (i : Fin n) (h : firstNeighbor G i = i) : i.val = 0 := by
  by_contra h0
  have := firstNeighbor_lt R hconn i (by omega)
  rw [h] at this; exact lt_irrefl _ this

theorem adj_iff_mem (A : AdjacencyList n G) (i j : Fin n) :
    G.Adj i j ↔ j.val ∈ A.rows[i.val]! := (A.represents i j).symm

theorem father_eq (A : AdjacencyList n G) (i : Fin n) :
    (prepare n A.rows).1[i.val]! = (firstNeighbor G i).val := by
  obtain ⟨-, h2, -⟩ := prepareAux_spec A.rows n (Array.replicate n 0)
  simp only [prepare]
  rw [h2 i.val i.isLt (by simp)]
  obtain ⟨r1, r2, r3, -⟩ := scanFirst_spec i.val A.rows[i.val]! i.val
  obtain ⟨f1, f2, f3⟩ := firstNeighbor_spec (G := G) i
  generalize (scanFirst i.val A.rows[i.val]! i.val).1 = r at *
  have f1' : (firstNeighbor G i).val ≤ i.val := f1
  apply le_antisymm
  · rcases f2 with f2 | ⟨f2, f2'⟩
    · rw [f2]; exact r1
    · exact r3 _ ((adj_iff_mem A i _).1 f2'.symm) f2
  · rcases r2 with r2 | ⟨r2, r2'⟩
    · omega
    · have hrn : r < n := A.bounded i r r2
      have := f3 ⟨r, hrn⟩ r2' ((adj_iff_mem A i ⟨r, hrn⟩).2 r2).symm
      exact this

end Graph

/-! ## Optimum sizes of prefixes -/

section Gamma
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem mpd_card_eq {U S T : Finset (Fin n)} (hS : MinimumPairedDominatesOn G U S)
    (hT : MinimumPairedDominatesOn G U T) : S.card = T.card :=
  le_antisymm (hS.2 T hT.1) (hT.2 S hS.1)

theorem two_le_card_of_pd {U S : Finset (Fin n)} (hU : U.Nonempty)
    (h : PairedDominatesOn G U S) : 2 ≤ S.card := by
  obtain ⟨hSU, hdom, M, hM⟩ := h
  obtain ⟨u, hu⟩ := hU
  have hv : ∃ v, v ∈ S := by
    by_cases huS : u ∈ S
    · exact ⟨u, huS⟩
    · obtain ⟨s, hs, -⟩ := hdom u hu huS; exact ⟨s, hs⟩
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw, -⟩ := hM.1 (hM.2 ⟨v, hv⟩)
  have hadj : G.Adj v w.1 := M.adj_sub hw
  exact Finset.one_lt_card.2 ⟨v, hv, w.1, w.2, G.ne_of_adj hadj⟩

theorem prefix_nonempty {r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (prefixVertices (n := n) r).Nonempty :=
  ⟨⟨0, by omega⟩, by simp [prefixVertices]; omega⟩

open Classical in
noncomputable def gam (G : SimpleGraph (Fin n)) (r : ℕ) : ℕ :=
  if h : ∃ S, MinimumPairedDominatesOn G (prefixVertices r) S then h.choose.card else 2

theorem gam_eq {r : ℕ} {S : Finset (Fin n)} (h : MinimumPairedDominatesOn G (prefixVertices r) S) :
    gam G r = S.card := by
  have hex : ∃ S, MinimumPairedDominatesOn G (prefixVertices r) S := ⟨S, h⟩
  rw [gam, dif_pos hex]
  exact mpd_card_eq hex.choose_spec h

theorem gam_one (hn : 1 ≤ n) : gam G 1 = 2 := by
  have : ¬ ∃ S, MinimumPairedDominatesOn G (prefixVertices 1) S := by
    rintro ⟨S, hS⟩
    have h2 := two_le_card_of_pd (prefix_nonempty le_rfl hn) hS.1
    have hsub : S ⊆ {⟨0, by omega⟩} := by
      intro v hv
      have := hS.1.1 hv
      simp [prefixVertices] at this
      simp [Fin.ext_iff, this]
    have := Finset.card_le_card hsub
    simp at this; omega
  rw [gam, dif_neg this]

theorem exists_mpd (R : OrderedRepresentation G) (hconn : G.Connected) :
    ∀ r, 2 ≤ r → r ≤ n → ∃ S, MinimumPairedDominatesOn G (prefixVertices r) S := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr hrn
  set i : Fin n := ⟨r - 1, by omega⟩ with hi
  have hri : r = i.val + 1 := by simp [hi]; omega
  rw [hri]
  have hk := firstNeighbor_lt R hconn i (by simp [hi]; omega)
  set k := firstNeighbor G i with hkdef
  by_cases hFF : firstNeighbor G k = k
  · exact ⟨_, lemma_7 G R hconn i (ne_of_lt hk) hFF⟩
  · have hj : firstNeighbor G k < k := lt_of_le_of_ne (firstNeighbor_spec k).1 hFF
    set j := firstNeighbor G k with hjdef
    obtain ⟨L1, L2, L3⟩ := lemma_9 G R hconn i j k hj hk rfl rfl
    have hspec := lastNonneighbor_spec (G := G) j
    cases hl : lastNonneighbor G j with
    | none => exact ⟨_, L3 hl⟩
    | some l =>
      have hlj := (hspec.1 l hl).1
      by_cases hl0 : l.val = 0
      · have : l = ⟨0, by omega⟩ := Fin.ext hl0
        rw [this] at hl
        exact ⟨_, L2 hl⟩
      · have hlt : l.val + 1 < r := by
          have := Fin.lt_def.1 hlj; have := Fin.lt_def.1 hj; have := Fin.lt_def.1 hk; omega
        obtain ⟨S, hS⟩ := ih (l.val + 1) hlt (by omega) (by omega)
        exact ⟨_, L1 l (by omega) hl S hS⟩

theorem two_le_gam (R : OrderedRepresentation G) (hconn : G.Connected) {r : ℕ}
    (hr : 2 ≤ r) (hrn : r ≤ n) : 2 ≤ gam G r := by
  obtain ⟨S, hS⟩ := exists_mpd R hconn r hr hrn
  rw [gam_eq hS]
  exact two_le_card_of_pd (prefix_nonempty (by omega) (by omega)) hS.1

theorem gam_succ (R : OrderedRepresentation G) (hconn : G.Connected) {r : ℕ}
    (hr : 1 ≤ r) (hrn : r + 1 ≤ n) : gam G r ≤ gam G (r + 1) := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have : r = 1 := by omega
    subst this
    rw [gam_one (by omega)]
    exact two_le_gam R hconn le_rfl hrn
  · obtain ⟨S, hS⟩ := exists_mpd R hconn r h (by omega)
    obtain ⟨T, hT⟩ := exists_mpd R hconn (r + 1) (by omega) hrn
    rw [gam_eq hS, gam_eq hT]
    exact lemma_8 G R hconn r h hrn S T hS hT

theorem gam_mono (R : OrderedRepresentation G) (hconn : G.Connected) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) : gam G a ≤ gam G b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (ih (by omega)) (gam_succ R hconn (by omega) hb)

end Gamma

/-! ## Loop invariant -/

section Loop
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def Dm (s : MPDIState) (v : Fin n) : Prop := s.dominated[v.val]! = true

def Sel (n : ℕ) (s : MPDIState) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => s.selected[v.val]! = true)

def wt (A : AdjacencyList n G) (v : Fin n) : ℕ := 4 * (A.rows[v.val]!).length + 3

def Inv (A : AdjacencyList n G) (c0 r : ℕ) (s : MPDIState) : Prop :=
  s.dominated.size = n ∧ s.selected.size = n ∧
  (∀ v : Fin n, r ≤ v.val → Dm s v) ∧
  (∀ v : Fin n, Dm s v → v ∉ Sel n s → ∃ w ∈ Sel n s, G.Adj v w) ∧
  (∃ p : Fin n → Fin n, ∀ v ∈ Sel n s, p v ∈ Sel n s ∧ G.Adj v (p v) ∧ p (p v) = v) ∧
  (∀ v ∈ Sel n s, ∀ w : Fin n, v ≤ w → w.val < r → Dm s w) ∧
  (∀ v ∈ Sel n s, ∀ w : Fin n, G.Adj v w → w.val < r → Dm s w) ∧
  (∀ u : Fin n, u.val < r → ¬ Dm s u → (∀ w : Fin n, u < w → w.val < r → Dm s w) →
      (Sel n s).card + gam G (u.val + 1) ≤ gam G n) ∧
  ((∀ w : Fin n, w.val < r → Dm s w) → (Sel n s).card ≤ gam G n) ∧
  s.cost ≤ c0 + 16 * (n - r) + ∑ v ∈ Sel n s, wt A v

theorem inv_post (A : AdjacencyList n G) {c0 r : ℕ} {s t : MPDIState} (hr : r < n)
    (hinv : Inv A c0 (r + 1) s) (hi : ¬ Dm s ⟨r, hr⟩)
    (ht1 : t.dominated.size = n) (ht2 : t.selected.size = n)
    (a b : Fin n) (hSel : Sel n t = Sel n s ∪ {a, b})
    (ha : a ∉ Sel n s) (hb : b ∉ Sel n s) (hab : G.Adj a b)
    (Mk : Fin n → Prop) (hD : ∀ v, Dm t v ↔ Dm s v ∨ Mk v) (hMi : Mk ⟨r, hr⟩)
    (hM2 : ∀ v, Mk v → v = a ∨ v = b ∨ G.Adj v a ∨ G.Adj v b)
    (hM5 : ∀ w : Fin n, (a ≤ w ∨ b ≤ w) → w.val < r → Dm t w)
    (hM6 : ∀ w : Fin n, (G.Adj a w ∨ G.Adj b w) → w.val < r → Dm t w)
    (hcount : ∀ u : Fin n, u.val < r → ¬ Dm t u → gam G (u.val + 1) + 2 ≤ gam G (r + 1))
    (hg2 : 2 ≤ gam G (r + 1))
    (hcost : t.cost ≤ s.cost + 16 + wt A a + wt A b) :
    Inv A c0 r t := by
  obtain ⟨-, -, I1, I2, ⟨p, I3⟩, I5, I6, I7, I8, I9⟩ := hinv
  have hne : a ≠ b := G.ne_of_adj hab
  have hdisj : Disjoint (Sel n s) {a, b} := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp at hy
    rcases hy with rfl | rfl <;> rintro rfl <;> contradiction
  have hcard : (Sel n t).card = (Sel n s).card + 2 := by
    rw [hSel, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne]
  have hsum : ∑ v ∈ Sel n t, wt A v = ∑ v ∈ Sel n s, wt A v + (wt A a + wt A b) := by
    rw [hSel, Finset.sum_union hdisj, Finset.sum_pair hne]
  have hmem : ∀ v, v ∈ Sel n t ↔ v ∈ Sel n s ∨ v = a ∨ v = b := by
    intro v; rw [hSel]; simp; tauto
  have hDs : ∀ v, Dm s v → Dm t v := fun v h => (hD v).2 (Or.inl h)
  have hI7 : (Sel n s).card + gam G (r + 1) ≤ gam G n := I7 ⟨r, hr⟩ (by simp) hi (fun w hw hw' => by
    have : r < w.val := hw; omega)
  refine ⟨ht1, ht2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Nat.eq_or_lt_of_le hv with h | h
    · have : v = ⟨r, hr⟩ := Fin.ext h.symm
      subst this; exact (hD _).2 (Or.inr hMi)
    · exact hDs v (I1 v h)
  · intro v hv hvS
    have hvS' : v ∉ Sel n s ∧ v ≠ a ∧ v ≠ b := by
      rw [hmem] at hvS; tauto
    rcases (hD v).1 hv with h | h
    · obtain ⟨w, hw, hadj⟩ := I2 v h hvS'.1
      exact ⟨w, (hmem w).2 (Or.inl hw), hadj⟩
    · rcases hM2 v h with h | h | h | h
      · exact absurd h hvS'.2.1
      · exact absurd h hvS'.2.2
      · exact ⟨a, (hmem a).2 (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨b, (hmem b).2 (Or.inr (Or.inr rfl)), h⟩
  · refine ⟨fun v => if v = a then b else if v = b then a else p v, ?_⟩
    intro v hv
    rcases (hmem v).1 hv with h | rfl | rfl
    · have hva : v ≠ a := fun e => ha (e ▸ h)
      have hvb : v ≠ b := fun e => hb (e ▸ h)
      obtain ⟨h1, h2, h3⟩ := I3 v h
      have hpa : p v ≠ a := fun e => ha (e ▸ h1)
      have hpb : p v ≠ b := fun e => hb (e ▸ h1)
      simp only [hva, hvb, hpa, hpb, if_false]
      exact ⟨(hmem _).2 (Or.inl h1), h2, h3⟩
    · simp only [if_true, hne.symm, if_false]
      exact ⟨(hmem _).2 (Or.inr (Or.inr rfl)), hab, trivial⟩
    · simp only [hne.symm, if_true, if_false]
      exact ⟨(hmem _).2 (Or.inr (Or.inl rfl)), hab.symm, trivial⟩
  · intro v hv w hvw hw
    rcases (hmem v).1 hv with h | rfl | rfl
    · exact hDs w (I5 v h w hvw (by omega))
    · exact hM5 w (Or.inl hvw) hw
    · exact hM5 w (Or.inr hvw) hw
  · intro v hv w hvw hw
    rcases (hmem v).1 hv with h | rfl | rfl
    · exact hDs w (I6 v h w hvw (by omega))
    · exact hM6 w (Or.inl hvw) hw
    · exact hM6 w (Or.inr hvw) hw
  · intro u hu hnu _
    have := hcount u hu hnu
    omega
  · intro _; omega
  · rw [hsum]
    have : n - r = n - (r + 1) + 1 := by omega
    rw [this]; omega

theorem inv_skip (A : AdjacencyList n G) {c0 r : ℕ} {s : MPDIState} (hr : r < n)
    (hinv : Inv A c0 (r + 1) s) (hi : Dm s ⟨r, hr⟩) (t : MPDIState)
    (h1 : t.dominated = s.dominated) (h2 : t.selected = s.selected)
    (h3 : t.cost ≤ s.cost + 16) : Inv A c0 r t := by
  have hD : ∀ v : Fin n, Dm t v ↔ Dm s v := fun v => by simp [Dm, h1]
  have hS : Sel n t = Sel n s := by simp [Sel, h2]
  obtain ⟨J1, J2, I1, I2, I3, I5, I6, I7, I8, I9⟩ := hinv
  simp only [Inv, hD, hS, h1, h2]
  refine ⟨J1, J2, ?_, I2, I3, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Nat.eq_or_lt_of_le hv with h | h
    · have : v = ⟨r, hr⟩ := Fin.ext h.symm
      subst this; exact hi
    · exact I1 v h
  · intro v hv w hvw hw; exact I5 v hv w hvw (by omega)
  · intro v hv w hvw hw; exact I6 v hv w hvw (by omega)
  · intro u hu hnu hw
    refine I7 u (by omega) hnu (fun w h h' => ?_)
    rcases Nat.lt_or_ge w.val r with h'' | h''
    · exact hw w h h''
    · have : w = ⟨r, hr⟩ := Fin.ext (by simp only; omega)
      subst this; exact hi
  · intro hw
    refine I8 (fun w h => ?_)
    rcases Nat.lt_or_ge w.val r with h'' | h''
    · exact hw w h''
    · have : w = ⟨r, hr⟩ := Fin.ext (by simp only; omega)
      subst this; exact hi
  · have : n - r = n - (r + 1) + 1 := by omega
    rw [this]; omega

theorem dm_markClosed (A : AdjacencyList n G) (w : Fin n) (s : MPDIState)
    (hs : s.dominated.size = n) (v : Fin n) :
    Dm (markClosed A.rows w.val s) v ↔ v = w ∨ G.Adj w v ∨ Dm s v := by
  rw [Dm, (markClosed_spec A.rows w.val s).2.2.2 v.val (by omega), adj_iff_mem A, Fin.ext_iff]
  rfl

theorem sel_markClosed (rows : Array (List ℕ)) (w : ℕ) (s : MPDIState) :
    Sel n (markClosed rows w s) = Sel n s := by
  simp [Sel, (markClosed_spec rows w s).2.1]

theorem sel_selectPair (a b : Fin n) (s : MPDIState) (hs : s.selected.size = n) :
    Sel n (selectPair a.val b.val s) = Sel n s ∪ {a, b} := by
  ext v
  simp only [Sel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  rw [(selectPair_spec a.val b.val s).2.2.2 v.val (by omega), Fin.ext_iff, Fin.ext_iff]
  tauto

theorem inv_step (R : OrderedRepresentation G) (hconn : G.Connected) (hn : 2 ≤ n)
    (A : AdjacencyList n G) {c0 r : ℕ} {s : MPDIState} (hr : r < n)
    (hinv : Inv A c0 (r + 1) s) :
    Inv A c0 r (mpdiStep A.rows (prepare n A.rows).1 r { s with cost := s.cost + 2 }) := by
  set i : Fin n := ⟨r, hr⟩ with hidef
  have hds : s.dominated.size = n := hinv.1
  have hss : s.selected.size = n := hinv.2.1
  have hfi : (prepare n A.rows).1[r]! = (firstNeighbor G i).val := father_eq A i
  simp only [mpdiStep]
  by_cases hD : Dm s i
  · have hD' : s.dominated[r]! = true := hD
    simp only [hD', if_true]
    exact inv_skip A hr hinv hD _ rfl rfl (by simp)
  · have hD' : s.dominated[r]! = false := by simpa [Dm] using hD
    simp only [hD', hfi]
    rw [if_neg (by simp)]
    obtain ⟨fk1, fk2, fk3⟩ := firstNeighbor_spec (G := G) i
    have hI5 := hinv.2.2.2.2.2.1
    have hI6 := hinv.2.2.2.2.2.2.1
    have hiv : i.val = r := rfl
    by_cases hki : firstNeighbor G i = i
    · -- the vertex has no earlier neighbour, so it is vertex 0
      have hr0 : r = 0 := by
        have := eq_zero_of_firstNeighbor_eq R hconn i hki; rw [hiv] at this; exact this
      have hne : ((firstNeighbor G i).val != r) = false := by rw [hki, hiv]; simp
      rw [if_neg (by simp [hne])]
      set one : Fin n := ⟨1, by omega⟩ with honedef
      have h01 : G.Adj i one := by
        have h1 := firstNeighbor_lt R hconn one (by simp [one])
        rcases (firstNeighbor_spec one).2.1 with h | ⟨_, h⟩
        · exact absurd h (ne_of_lt h1)
        · have : firstNeighbor G one = i := Fin.ext (by
            have h1' : (firstNeighbor G one).val < 1 := h1
            rw [hiv]; omega)
          rw [this] at h; exact h
      refine inv_post A hr hinv hD (by simp [selectPair, hds]) (by simp [selectPair, hss]) i one
        (sel_selectPair i one _ hss)
        (fun h => hD (hI5 _ h i le_rfl (by omega)))
        (fun h => hD (hI6 one h i h01.symm (by omega))) h01 (fun v => v = i) ?_ rfl
        (fun v h => Or.inl h) (fun w _ hw => absurd hw (by omega))
        (fun w _ hw => absurd hw (by omega)) (fun u hu => absurd hu (by omega)) ?_ ?_
      · intro v
        simp only [Dm]
        rw [getElem!_set!_bool _ _ _ _ (by simp [selectPair]; omega)]
        by_cases h : r = v.val
        · have : v = i := Fin.ext h.symm
          simp [h, this]
        · have : v ≠ i := fun e => h (by rw [e])
          simp [h, this, selectPair]
      · rw [hr0, zero_add, gam_one (by omega)]
      · simp [selectPair]; omega
    · set k := firstNeighbor G i with hkdef
      have hk : k < i := lt_of_le_of_ne fk1 hki
      have hadjki : G.Adj k i := by
        rcases fk2 with h | ⟨_, h⟩
        · exact absurd h hki
        · exact h
      have hkv : k.val < r := hk
      have hne : (k.val != r) = true := by simp; omega
      rw [if_pos hne]
      have hfk : (prepare n A.rows).1[k.val]! = (firstNeighbor G k).val := father_eq A k
      rw [hfk]
      have hkNotSel : k ∉ Sel n s := fun h => hD (hI6 k h i hadjki (by omega))
      -- every vertex from k to i is adjacent to k
      have hcov_k : ∀ w : Fin n, k < w → w ≤ i → G.Adj k w :=
        observation_5 G R i k hk hadjki.symm
      by_cases hkk : firstNeighbor G k = k
      · rw [hkk, if_neg (by simp)]
        have hk0 : k.val = 0 := eq_zero_of_firstNeighbor_eq R hconn k hkk
        have hsz : (selectPair r k.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 }).dominated.size = n := by
          simpa [selectPair] using hds
        have hDt : ∀ v, Dm (markClosed A.rows k.val (selectPair r k.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 })) v ↔
            Dm s v ∨ (v = k ∨ G.Adj k v) := by
          intro v
          rw [dm_markClosed A k _ hsz]
          simp only [Dm, selectPair]; tauto
        have hM5 : ∀ w : Fin n, w.val < r → Dm (markClosed A.rows k.val (selectPair r k.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 })) w := by
          intro w hw
          rw [hDt]; right
          rcases Nat.eq_or_lt_of_le (Nat.zero_le w.val) with h | h
          · left; exact Fin.ext (by omega)
          · right; exact hcov_k w (by rw [Fin.lt_def]; omega) (by rw [Fin.le_def]; omega)
        refine inv_post A hr hinv hD (by rw [(markClosed_spec _ _ _).1]; exact hsz)
          (by rw [(markClosed_spec _ _ _).2.1, (selectPair_spec _ _ _).2.1]; exact hss) i k
          (by rw [sel_markClosed]; exact sel_selectPair i k _ hss)
          (fun h => hD (hI5 _ h i le_rfl (by omega))) hkNotSel hadjki.symm
          (fun v => v = k ∨ G.Adj k v) hDt (Or.inr hadjki) ?_
          (fun w _ hw => hM5 w hw) (fun w _ hw => hM5 w hw)
          (fun u hu hnu => absurd (hM5 u hu) hnu)
          (two_le_gam R hconn (by omega) (by omega)) ?_
        · rintro v (h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        · rw [(markClosed_spec _ _ _).2.2.1]; simp [selectPair, wt]; omega
      · have hj : firstNeighbor G k < k := lt_of_le_of_ne (firstNeighbor_spec k).1 hkk
        set j := firstNeighbor G k with hjdef
        have hadjjk : G.Adj j k := by
          rcases (firstNeighbor_spec (G := G) k).2.1 with h | ⟨_, h⟩
          · exact absurd h hkk
          · exact h
        have hjk : (j.val != k.val) = true := by
          have := Fin.lt_def.1 hj; simp; omega
        rw [if_pos hjk]
        have hcov_j : ∀ w : Fin n, j < w → w ≤ k → G.Adj j w :=
          observation_5 G R k j hj hadjjk.symm
        have hsz : (selectPair k.val j.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 }).dominated.size = n := by
          simpa [selectPair] using hds
        have hsz2 : (markClosed A.rows k.val (selectPair k.val j.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 })).dominated.size = n := by
          rw [(markClosed_spec _ _ _).1]; exact hsz
        set t := markClosed A.rows j.val (markClosed A.rows k.val (selectPair k.val j.val
            { dominated := s.dominated, selected := s.selected, cost := s.cost + 2 + 2 + 2 + 2 }))
          with htdef
        have hDt : ∀ v, Dm t v ↔ Dm s v ∨ (v = j ∨ G.Adj j v ∨ v = k ∨ G.Adj k v) := by
          intro v
          rw [htdef, dm_markClosed A j _ hsz2, dm_markClosed A k _ hsz]
          simp only [Dm, selectPair]; tauto
        have hcov : ∀ w : Fin n, j ≤ w → w ≤ i → Dm t w := by
          intro w hjw hwi
          rw [hDt]; right
          rcases eq_or_lt_of_le hjw with h | h
          · exact Or.inl h.symm
          · rcases le_or_gt w k with h' | h'
            · exact Or.inr (Or.inl (hcov_j w h h'))
            · exact Or.inr (Or.inr (Or.inr (hcov_k w h' hwi)))
        have hjv : j.val < k.val := hj
        refine inv_post A hr hinv hD (by rw [htdef, (markClosed_spec _ _ _).1]; exact hsz2) ?_ k j ?_
          hkNotSel (fun h => hD (hI5 _ h i (le_of_lt (lt_trans hj hk)) (by omega)))
          hadjjk.symm
          (fun v => v = j ∨ G.Adj j v ∨ v = k ∨ G.Adj k v) ?_ (Or.inr (Or.inr (Or.inr hadjki)))
          ?_ ?_ ?_ ?_ (two_le_gam R hconn (by omega) (by omega)) ?_
        · rw [htdef, (markClosed_spec _ _ _).2.1, (markClosed_spec _ _ _).2.1,
            (selectPair_spec _ _ _).2.1]; exact hss
        · rw [htdef, sel_markClosed, sel_markClosed]; exact sel_selectPair k j _ hss
        · exact hDt
        · rintro v (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h.symm))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h.symm))
        · intro w hw hwr
          refine hcov w ?_ (by rw [Fin.le_def]; omega)
          rcases hw with h | h
          · exact le_trans (le_of_lt hj) h
          · exact h
        · intro w hw _
          rw [hDt]; right
          rcases hw with h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
        · intro u hu hnu
          have huj : u < j := by
            by_contra h
            exact hnu (hcov u (not_lt.1 h) (by rw [Fin.le_def]; omega))
          have hnadj : ¬ G.Adj u j := fun h => hnu ((hDt u).2 (Or.inr (Or.inr (Or.inl h.symm))))
          obtain ⟨L1, L2, L3⟩ := lemma_9 G R hconn i j k hj hk rfl rfl
          have hspec := lastNonneighbor_spec (G := G) j
          cases hl : lastNonneighbor G j with
          | none => exact absurd (hspec.2 hl u huj) hnadj
          | some l =>
            obtain ⟨hlj, hlnadj, hlmax⟩ := hspec.1 l hl
            have hul : u ≤ l := hlmax u huj hnadj
            by_cases hl0 : l.val = 0
            · have hl' : l = ⟨0, by omega⟩ := Fin.ext hl0
              rw [hl'] at hl hlnadj
              have hu0 : u.val = 0 := by have := Fin.le_def.1 hul; simp at this; omega
              have hj1 : j.val ≠ 1 := by
                intro hj1
                have hone : (⟨1, by omega⟩ : Fin n) = j := Fin.ext hj1.symm
                have h1 := firstNeighbor_lt R hconn ⟨1, by omega⟩ (by simp)
                rcases (firstNeighbor_spec (G := G) ⟨1, by omega⟩).2.1 with h | ⟨_, h⟩
                · exact absurd h (ne_of_lt h1)
                · have : firstNeighbor G ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
                    have := Fin.lt_def.1 h1; simp at this; simp; omega)
                  rw [this, hone] at h; exact hlnadj h
              have hj0 : j.val ≠ 0 := by have := Fin.lt_def.1 hlj; simp at this; omega
              have hcard := gam_eq (L2 hl)
              rw [hu0, zero_add, gam_one (by omega)]
              rw [show r + 1 = i.val + 1 from rfl, hcard]
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
                Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
                Finset.card_pair (by intro h; rw [Fin.ext_iff] at h; omega)]
            · obtain ⟨S, hS⟩ := exists_mpd R hconn (l.val + 1) (by omega)
                (by have := l.isLt; omega)
              have hU := L1 l (by omega) hl S hS
              have hdisj : Disjoint S {j, k} := by
                rw [Finset.disjoint_iff_ne]; intro x hx y hy
                have hxl : x.val < l.val + 1 := by
                  have := hS.1.1 hx; simp [prefixVertices] at this
                  exact Nat.lt_succ_of_le (Fin.le_def.1 this)
                have hlj' := Fin.lt_def.1 hlj
                simp at hy
                rcases hy with rfl | rfl <;> intro e <;> rw [e] at hxl <;> omega
              have h1 : gam G (r + 1) = S.card + 2 := by
                rw [show r + 1 = i.val + 1 from rfl, gam_eq hU, Finset.card_union_of_disjoint hdisj,
                  Finset.card_pair (ne_of_lt hj)]
              have h2 : gam G (u.val + 1) ≤ gam G (l.val + 1) :=
                gam_mono R hconn (by omega) (by have := Fin.le_def.1 hul; omega)
                  (by have := l.isLt; omega)
              rw [gam_eq hS] at h2
              omega
        · rw [htdef, (markClosed_spec _ _ _).2.2.1, (markClosed_spec _ _ _).2.2.1]
          simp [selectPair, wt]; omega

theorem loop_inv (R : OrderedRepresentation G) (hconn : G.Connected) (hn : 2 ≤ n)
    (A : AdjacencyList n G) {c0 : ℕ} : ∀ r, r ≤ n → ∀ s, Inv A c0 r s →
    ∃ t, Inv A c0 0 t ∧ mpdiLoop A.rows (prepare n A.rows).1 r s = { t with cost := t.cost + 1 }
  | 0, _, s, h => ⟨s, h, rfl⟩
  | r + 1, hr, s, h => by
    simp only [mpdiLoop]
    exact loop_inv R hconn hn A r (by omega) _ (inv_step R hconn hn A (by omega) h)

theorem inv_init (R : OrderedRepresentation G) (hconn : G.Connected) (hn : 2 ≤ n)
    (A : AdjacencyList n G) (c0 : ℕ) :
    Inv A c0 n ⟨Array.replicate n false, Array.replicate n false, c0⟩ := by
  have hD : ∀ v : Fin n, ¬ Dm ⟨Array.replicate n false, Array.replicate n false, c0⟩ v := by
    intro v; simp [Dm, getElem!_pos, v.isLt]
  have hS : Sel n ⟨Array.replicate n false, Array.replicate n false, c0⟩ = ∅ := by
    ext v; simp [Sel, getElem!_pos, v.isLt]
  refine ⟨by simp, by simp, fun v hv => absurd v.isLt (by omega), fun v h => absurd h (hD v),
    ⟨id, by simp [hS]⟩, by simp [hS], by simp [hS], ?_, by simp [hS], by simp [hS]⟩
  intro u hu _ _
  rw [hS, Finset.card_empty, zero_add]
  exact gam_mono R hconn (by omega) (by omega) le_rfl

end Loop

/-! ## Edge count -/

theorem row_length {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjacencyList n G) (v : Fin n) :
    (A.rows[v.val]!).length = (Finset.univ.filter (G.Adj v)).card := by
  rw [← List.toFinset_card_of_nodup (A.nodup v)]
  have : (A.rows[v.val]!).toFinset = (Finset.univ.filter (G.Adj v)).map Fin.valEmbedding := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · intro hx
      exact ⟨⟨x, A.bounded v x hx⟩, (A.represents v ⟨x, A.bounded v x hx⟩).1 hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (A.represents v w).2 hw
  rw [this, Finset.card_map]

theorem sum_degrees {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∑ v : Fin n, (Finset.univ.filter (G.Adj v)).card = 2 * edgeCount G := by
  classical
  have hX : edgeCount G = ∑ v : Fin n, ∑ w : Fin n, if v < w ∧ G.Adj v w then 1 else 0 := by
    unfold edgeCount
    rw [Finset.card_filter]
    rw [show (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ
      from rfl, Finset.sum_product]
    congr 1; ext v; congr 1; ext w; congr 1
  have hsplit : ∀ v w : Fin n, (if G.Adj v w then 1 else 0) =
      (if v < w ∧ G.Adj v w then 1 else 0) + (if w < v ∧ G.Adj w v then 1 else 0) := by
    intro v w
    by_cases h : G.Adj v w
    · have hne := G.ne_of_adj h
      rcases lt_or_gt_of_ne hne with h' | h'
      · simp [h, h', not_lt.2 (le_of_lt h')]
      · simp [h, h', h.symm, not_lt.2 (le_of_lt h')]
    · simp only [h, if_false]
      have : ¬ G.Adj w v := fun h' => h h'.symm
      simp [this]
  calc ∑ v : Fin n, (Finset.univ.filter (G.Adj v)).card
      = ∑ v : Fin n, ∑ w : Fin n, (if G.Adj v w then 1 else 0) := by
        congr 1; ext v; rw [Finset.card_filter]
    _ = ∑ v : Fin n, ∑ w : Fin n, (if v < w ∧ G.Adj v w then 1 else 0) +
        ∑ v : Fin n, ∑ w : Fin n, (if w < v ∧ G.Adj w v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; congr 1; ext v
        rw [← Finset.sum_add_distrib]; congr 1; ext w; exact hsplit v w
    _ = 2 * edgeCount G := by
        rw [Finset.sum_comm (f := fun v w => if w < v ∧ G.Adj w v then 1 else 0), ← hX]; ring


end PDIProof

open PDIProof in
theorem solution :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) (R : OrderedRepresentation G), G.Connected →
      ∀ A : AdjacencyList n G,
        MinimumPairedDominatesOn G Finset.univ (resultSet n (runMPDI n A.rows)) ∧
        (runMPDI n A.rows).cost ≤ C * (n + edgeCount G) := by
  classical
  refine ⟨40, by norm_num, fun n hn G R hconn A => ?_⟩
  set c0 := (prepare n A.rows).2 + 2 * n + 2 with hc0
  obtain ⟨t, hinv, ht⟩ := loop_inv R hconn hn A n le_rfl _ (inv_init R hconn hn A c0)
  obtain ⟨J1, J2, I1, I2, ⟨p, I3⟩, -, -, -, I8, I9⟩ := hinv
  have hrun : runMPDI n A.rows = ⟨(collectSelected t.selected n []).1,
      t.cost + 1 + (collectSelected t.selected n []).2 + 1⟩ := by
    simp only [runMPDI]; rw [ht]
  obtain ⟨hc1, hc2⟩ := collectSelected_spec t.selected n []
  have hres : resultSet n (runMPDI n A.rows) = Sel n t := by
    ext v; rw [hrun]; simp [resultSet, Sel, hc1, v.isLt]
  rw [hres]
  constructor
  · -- the selected set is a minimum paired-dominating set
    have hPD : PairedDominatesOn G Finset.univ (Sel n t) := by
      refine ⟨Finset.subset_univ _, fun v _ hv => I2 v (I1 v (Nat.zero_le _)) hv, ?_⟩
      let M : (G.induce ((Sel n t : Finset (Fin n)) : Set (Fin n))).Subgraph :=
        { verts := Set.univ
          Adj := fun x y => p x.1 = y.1
          adj_sub := fun {x y} h => by
            simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
            rw [← h]; exact (I3 x.1 x.2).2.1
          edge_vert := fun _ => Set.mem_univ _
          symm := ⟨fun x y h => by
            change p y.1 = x.1
            rw [← h]; exact (I3 x.1 x.2).2.2⟩ }
      refine ⟨M, ⟨fun v _ => ⟨⟨p v.1, (I3 v.1 v.2).1⟩, rfl, fun y hy => Subtype.ext (show p v.1 = y.1 from hy).symm⟩,
        fun _ => Set.mem_univ _⟩⟩
    refine ⟨hPD, fun T hT => ?_⟩
    have hcard := I8 (fun w hw => absurd hw (Nat.not_lt_zero _))
    have huniv : (prefixVertices n : Finset (Fin n)) = Finset.univ := by
      ext v; simp [prefixVertices, v.isLt]
    obtain ⟨S, hS⟩ := exists_mpd R hconn n hn le_rfl
    rw [gam_eq hS] at hcard
    rw [huniv] at hS
    exact le_trans hcard (hS.2 T hT)
  · -- the cost bound
    rw [hrun]
    simp only
    have hL : ∑ v : Fin n, (A.rows[v.val]!).length = 2 * edgeCount G := by
      rw [← sum_degrees (G := G)]
      exact Finset.sum_congr rfl (fun v _ => row_length A v)
    have hsel : ∑ v ∈ Sel n t, wt A v ≤ ∑ v : Fin n, wt A v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hwt : ∑ v : Fin n, wt A v = 4 * (2 * edgeCount G) + 3 * n := by
      simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, hL]
      simp; ring
    obtain ⟨-, -, hp⟩ := prepareAux_spec A.rows n (Array.replicate n 0)
    have hrange : ∑ v ∈ Finset.range n, (6 * (A.rows[v]!).length + 6)
        = 6 * (2 * edgeCount G) + 6 * n := by
      rw [← Fin.sum_univ_eq_sum_range (fun v => 6 * (A.rows[v]!).length + 6) n]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hL]
      simp; ring
    have hprep : (prepare n A.rows).2 ≤ n + 1 + (6 * (2 * edgeCount G) + 6 * n) + 1 := by
      simp only [prepare]; omega
    rw [Nat.sub_zero] at I9
    nlinarith
