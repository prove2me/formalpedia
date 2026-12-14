-- Prove2me | solution 1 for EPRPhase.claim_6_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:14:27.118461+00:00
-- url     : https://prove2.me/submissions/97b4758b-4bff-4c7e-bc5a-0919e46fbc60

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

namespace P2M_5e1a1bf0

/-- Adjacency in the token graph: move one token along an edge of `G`. -/
lemma tokenGraph_adj_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (v w : KSet V k) :
    (tokenGraph G k).Adj v w ↔
      ∃ a ∈ v.1, ∃ b, b ∉ v.1 ∧ G.Adj a b ∧ w.1 = insert b (v.1.erase a) := by
  unfold tokenGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    have h' : ∃ a b, symmDiff v.1 w.1 = {a, b} ∧ a ∈ v.1 ∧ b ∈ w.1 ∧ G.Adj a b := by
      rcases h with h | ⟨a, b, hab, ha, hb, hadj⟩
      · exact h
      · exact ⟨b, a, by rw [symmDiff_comm, hab, Finset.pair_comm], hb, ha, hadj.symm⟩
    obtain ⟨a, b, hab, ha, hb, hadj⟩ := h'
    have hmem : ∀ x, x ∈ symmDiff v.1 w.1 ↔ x = a ∨ x = b := by
      intro x
      rw [hab]
      simp
    have haw : a ∉ w.1 := by
      intro haw
      have := (hmem a).2 (Or.inl rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    have hbv : b ∉ v.1 := by
      intro hbv
      have := (hmem b).2 (Or.inr rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    refine ⟨a, ha, b, hbv, hadj, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxv : x ∈ v.1
      · right
        refine ⟨?_, hxv⟩
        rintro rfl
        exact haw hx
      · left
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inr ⟨hx, hxv⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact absurd ha hxv
        · rfl
    · rintro (rfl | ⟨hxa, hxv⟩)
      · exact hb
      · by_contra hxw
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inl ⟨hxv, hxw⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact hxa rfl
        · exact hbv hxv
  · rintro ⟨a, ha, b, hb, hadj, hw⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hb ha
    refine ⟨?_, Or.inl ⟨a, b, ?_, ha, ?_, hadj⟩⟩
    · intro hvw
      subst hvw
      have h2 := ha
      rw [hw] at h2
      simp [hab] at h2
    · rw [hw]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxa : x = a
      · subst hxa
        simp [ha, hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [hb, hxa]
        · simp [hxa, hxb]
    · rw [hw]
      exact Finset.mem_insert_self _ _

lemma card_move {V : Type*} [DecidableEq V] (s : Finset V) (a b : V) (ha : a ∈ s) (hb : b ∉ s) :
    (insert b (s.erase a)).card = s.card := by
  have hb' : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
  have : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

lemma move_inj {V : Type*} [DecidableEq V] (s : Finset V) (a b a' b' : V) (ha : a ∈ s)
    (hb : b ∉ s) (h : insert b (s.erase a) = insert b' (s.erase a')) :
    a = a' ∧ b = b' := by
  have haa : a = a' := by
    by_contra hne
    have h1 : a ∈ insert b' (s.erase a') :=
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, ha⟩)
    rw [← h, Finset.mem_insert, Finset.mem_erase] at h1
    rcases h1 with h1 | h1
    · exact hb (h1 ▸ ha)
    · exact h1.1 rfl
  subst haa
  refine ⟨rfl, ?_⟩
  have h1 : b ∈ insert b' (s.erase a) := h ▸ Finset.mem_insert_self _ _
  rw [Finset.mem_insert, Finset.mem_erase] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1.2 hb

/-- Counting neighbours obtained by moving a token from `SA` to `SB`. -/
lemma card_filter_nbr {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (v : KSet V k)
    [Fintype ((tokenGraph G k).neighborSet v)]
    (Q : KSet V k → Prop) [DecidablePred Q] (SA SB : Finset V)
    (hSA : SA ⊆ v.1) (hSB : ∀ b ∈ SB, b ∉ v.1) (hadj : ∀ a ∈ SA, ∀ b ∈ SB, G.Adj a b)
    (hQ : ∀ w : KSet V k, ∀ a ∈ v.1, ∀ b, b ∉ v.1 → G.Adj a b →
      w.1 = insert b (v.1.erase a) → (Q w ↔ a ∈ SA ∧ b ∈ SB)) :
    (((tokenGraph G k).neighborFinset v).filter Q).card = SA.card * SB.card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p hp => (⟨insert p.2 (v.1.erase p.1), ?_⟩ : KSet V k)) ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [card_move v.1 p.1 p.2 (hSA h1) (hSB _ h2)]
    exact v.2
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, tokenGraph_adj_iff]
    refine ⟨⟨p.1, hSA h1, p.2, hSB _ h2, hadj _ h1 _ h2, rfl⟩, ?_⟩
    exact (hQ _ p.1 (hSA h1) p.2 (hSB _ h2) (hadj _ h1 _ h2) rfl).2 ⟨h1, h2⟩
  · intro p hp p' hp' heq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have heq' : insert p.2 (v.1.erase p.1) = insert p'.2 (v.1.erase p'.1) :=
      congrArg Subtype.val heq
    obtain ⟨e1, e2⟩ := move_inj v.1 p.1 p.2 p'.1 p'.2 (hSA h1) (hSB _ h2) heq'
    exact Prod.ext e1 e2
  · intro w hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, tokenGraph_adj_iff] at hw
    obtain ⟨⟨a, ha, b, hb, hab, hw'⟩, hQw⟩ := hw
    have := (hQ w a ha b hb hab hw').1 hQw
    exact ⟨(a, b), Finset.mem_product.2 this, Subtype.ext hw'.symm⟩

lemma lc_move {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset (α ⊕ β))
    (a b : α ⊕ β) (ha : a ∈ s) (hb : b ∉ s) :
    ((insert b (s.erase a)).filter (fun x => x.isLeft = true)).card +
        (if a.isLeft = true then 1 else 0) =
      (s.filter (fun x => x.isLeft = true)).card + (if b.isLeft = true then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_erase]
  have hb' : b ∉ (s.filter (fun x => x.isLeft = true)).erase a := by
    intro h
    exact hb (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
  by_cases hal : a.isLeft = true
  · have hmem : a ∈ s.filter (fun x => x.isLeft = true) := Finset.mem_filter.2 ⟨ha, hal⟩
    have hpos := Finset.card_pos.2 ⟨a, hmem⟩
    by_cases hbl : b.isLeft = true
    · rw [if_pos hbl, Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem hmem,
        if_pos hal, if_pos hbl]
      omega
    · rw [if_neg hbl, Finset.card_erase_of_mem hmem, if_pos hal, if_neg hbl]
      omega
  · have hnmem : a ∉ s.filter (fun x => x.isLeft = true) := by
      intro h
      exact hal (Finset.mem_filter.1 h).2
    rw [Finset.erase_eq_of_notMem hnmem] at hb' ⊢
    by_cases hbl : b.isLeft = true
    · rw [if_pos hbl, Finset.card_insert_of_notMem hb', if_neg hal, if_pos hbl]
    · rw [if_neg hbl, if_neg hal, if_neg hbl]

lemma lc_cases (L k j : ℕ) (v w : TokV L k) (hv : leftCount v = j) (a b : Fin L ⊕ Fin (L - 1))
    (ha : a ∈ v.1) (hb : b ∉ v.1) (hab : (KLL L).Adj a b) (hw : w.1 = insert b (v.1.erase a)) :
    (leftCount w = j + 1 ∧ a.isLeft = false ∧ b.isLeft = true) ∨
      (leftCount w + 1 = j ∧ a.isLeft = true ∧ b.isLeft = false) := by
  have h := lc_move v.1 a b ha hb
  unfold leftCount at hv ⊢
  rw [hw]
  rw [hv] at h
  rw [completeBipartiteGraph_adj] at hab
  rcases a with x | x <;> rcases b with y | y <;> simp at hab h ⊢ <;> omega

lemma card_univ_filter_isLeft (m n : ℕ) :
    ((Finset.univ : Finset (Fin m ⊕ Fin n)).filter (fun x => x.isLeft = true)).card = m := by
  have : (Finset.univ : Finset (Fin m ⊕ Fin n)).filter (fun x => x.isLeft = true) =
      (Finset.univ : Finset (Fin m)).map Function.Embedding.inl := by
    ext x
    cases x <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_univ_filter_not_isLeft (m n : ℕ) :
    ((Finset.univ : Finset (Fin m ⊕ Fin n)).filter (fun x => ¬ x.isLeft = true)).card = n := by
  have : (Finset.univ : Finset (Fin m ⊕ Fin n)).filter (fun x => ¬ x.isLeft = true) =
      (Finset.univ : Finset (Fin n)).map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end P2M_5e1a1bf0

open P2M_5e1a1bf0

open Classical in
theorem solution (L k j : ℕ) (hL : 2 ≤ L) (hk : k ≤ L - 1) (hj : j ≤ k) (v : TokV L k)
    (hv : leftCount v = j) :
    (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w = j + 1).card =
        (k - j) * (L - j) ∧
      (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w + 1 = j).card =
        j * (L - 1 - (k - j)) ∧
      (tokenGraph (KLL L) k).degree v = (k - j) * (L - j) + j * (L - 1 - (k - j)) := by
  have hvj : (v.1.filter (fun x => x.isLeft = true)).card = j := hv
  have hvk : v.1.card = k := v.2
  -- number of right tokens
  have hright : (v.1.filter (fun x => ¬ x.isLeft = true)).card = k - j := by
    have := Finset.card_filter_add_card_filter_not (s := v.1) (fun x => x.isLeft = true)
    omega
  -- free left vertices
  have hfreeL : ((Finset.univ.filter (fun x : Fin L ⊕ Fin (L - 1) => x.isLeft = true)) \ v.1).card
      = L - j := by
    rw [Finset.card_sdiff, card_univ_filter_isLeft]
    have : v.1 ∩ Finset.univ.filter (fun x : Fin L ⊕ Fin (L - 1) => x.isLeft = true) =
        v.1.filter (fun x => x.isLeft = true) := by
      ext x
      simp
    rw [this, hvj]
  -- free right vertices
  have hfreeR : ((Finset.univ.filter (fun x : Fin L ⊕ Fin (L - 1) => ¬ x.isLeft = true)) \ v.1).card
      = L - 1 - (k - j) := by
    rw [Finset.card_sdiff, card_univ_filter_not_isLeft]
    have : v.1 ∩ Finset.univ.filter (fun x : Fin L ⊕ Fin (L - 1) => ¬ x.isLeft = true) =
        v.1.filter (fun x => ¬ x.isLeft = true) := by
      ext x
      simp
    rw [this, hright]
  -- the two counts
  have h1 : (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w = j + 1).card =
      (k - j) * (L - j) := by
    rw [← hright, ← hfreeL]
    apply card_filter_nbr
    · exact Finset.filter_subset _ _
    · intro b hb
      exact (Finset.mem_sdiff.1 hb).2
    · intro a ha b hb
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hb).1).2
      rw [completeBipartiteGraph_adj]
      rcases a with x | x <;> rcases b with y | y <;> simp_all
    · intro w a ha b hb hab hw
      rcases lc_cases L k j v w hv a b ha hb hab hw with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · simp [e1, Sum.isLeft_eq_false.1 e2, e3, ha, hb]
      · simp [Sum.isRight_eq_false.2 e2, e3]
        omega
  have h2 : (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w + 1 = j).card =
      j * (L - 1 - (k - j)) := by
    have hprod : j * (L - 1 - (k - j)) = (v.1.filter (fun x => x.isLeft = true)).card *
        ((Finset.univ.filter (fun x : Fin L ⊕ Fin (L - 1) => ¬ x.isLeft = true)) \ v.1).card := by
      rw [hvj, hfreeR]
    rw [hprod]
    apply card_filter_nbr
    · exact Finset.filter_subset _ _
    · intro b hb
      exact (Finset.mem_sdiff.1 hb).2
    · intro a ha b hb
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hb).1).2
      rw [completeBipartiteGraph_adj]
      rcases a with x | x <;> rcases b with y | y <;> simp_all
    · intro w a ha b hb hab hw
      rcases lc_cases L k j v w hv a b ha hb hab hw with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · simp [e2, Sum.isRight_eq_false.2 e3]
        omega
      · simp [e1, e2, Sum.isLeft_eq_false.1 e3, ha, hb]
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (tokenGraph (KLL L) k).neighborFinset v) (fun w => leftCount w = j + 1)
  have hcongr : ((tokenGraph (KLL L) k).neighborFinset v).filter
      (fun w => ¬ leftCount w = j + 1) =
      ((tokenGraph (KLL L) k).neighborFinset v).filter (fun w => leftCount w + 1 = j) := by
    apply Finset.filter_congr
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, tokenGraph_adj_iff] at hw
    obtain ⟨a, ha, b, hb, hab, hw'⟩ := hw
    rcases lc_cases L k j v w hv a b ha hb hab hw' with ⟨e1, -, -⟩ | ⟨e1, -, -⟩
    · omega
    · omega
  rw [hcongr] at hsplit
  exact hsplit.symm
