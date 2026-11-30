-- Prove2me | solution 1 for AlmostKing.Query.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:50.449191+00:00
-- url     : https://prove2.me/submissions/13e4e98f-325b-47a3-b6c1-4c466dafa894

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
import Theorems.hex_44.hex_96.Thm_AlmostKing_Query_lemma_14
open Finset Classical
namespace L9Aux
open AlmostKing.Query
theorem mem_outNbhd {V : Type*} [Fintype V] (D : Digraph V) (v u : V) :
    u ∈ outNbhd D v ↔ D.Adj v u := by
  unfold outNbhd; simp
theorem mem_outNbhdSet {V : Type*} [Fintype V] (D : Digraph V) (X : Finset V) (u : V) :
    u ∈ outNbhdSet D X ↔ ∃ v ∈ X, D.Adj v u := by
  unfold outNbhdSet; simp
theorem mem_courtUnion {V : Type*} {r : ℕ} (A : Fin r → Finset V) (v : V) :
    v ∈ courtUnion A ↔ ∃ i, v ∈ A i := by
  unfold courtUnion; simp
theorem mem_activeGroups {V : Type*} [Fintype V] {r : ℕ} (S : Digraph V) (A : Fin r → Finset V)
    (η : ℝ) (L : ℕ) (w : V) (i : Fin r) :
    i ∈ activeGroups S A η L w ↔ ⌈η * L⌉₊ ≤ ((A i).filter (S.Adj w)).card := by
  unfold activeGroups
  simp only [mem_filter, mem_univ, true_and]
  have : (outNbhd S w) ∩ A i = (A i).filter (S.Adj w) := by
    ext u; simp [mem_outNbhd, and_comm]
  rw [this]
theorem not_mem_activeGroups {V : Type*} [Fintype V] {r : ℕ} (S : Digraph V)
    (A : Fin r → Finset V) (η : ℝ) (L : ℕ) (w : V) (i : Fin r) :
    i ∉ activeGroups S A η L w ↔ (((A i).filter (S.Adj w)).card : ℝ) < η * L := by
  rw [mem_activeGroups, not_le, Nat.lt_ceil]
def ecoord {P : Type*} [Fintype P] [DecidableEq P] {s : ℕ} (a : Fin s) (U : Finset P)
    (T : Fin s → P → Finset P) : Finset (Fin s → P) :=
  univ.filter (fun ω => ω a ∈ U ∧ ∀ c, c ≠ a → ω c ∈ T c (ω a))
theorem mem_ecoord {P : Type*} [Fintype P] [DecidableEq P] {s : ℕ} (a : Fin s) (U : Finset P)
    (T : Fin s → P → Finset P) (ω : Fin s → P) :
    ω ∈ ecoord a U T ↔ ω a ∈ U ∧ ∀ c, c ≠ a → ω c ∈ T c (ω a) := by
  simp [ecoord]
theorem card_ecoord {P : Type*} [Fintype P] [DecidableEq P] {s : ℕ} (a : Fin s) (U : Finset P)
    (T : Fin s → P → Finset P) :
    (ecoord a U T).card = ∑ p ∈ U, ∏ c ∈ univ.erase a, (T c p).card := by
  have hset : ecoord a U T
      = U.biUnion (fun p => Fintype.piFinset (fun c => if c = a then {p} else T c p)) := by
    ext ω
    rw [mem_ecoord]
    simp only [mem_biUnion, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hU, hT⟩
      refine ⟨ω a, hU, fun c => ?_⟩
      split_ifs with h
      · subst h; simp
      · exact hT c h
    · rintro ⟨p, hp, h⟩
      have ha : ω a = p := by simpa using h a
      refine ⟨ha ▸ hp, fun c hc => ?_⟩
      have := h c
      rw [if_neg hc] at this
      rw [ha]; exact this
  rw [hset, card_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ a)]
    simp only [↓reduceIte, card_singleton, one_mul]
    apply prod_congr rfl
    intro c hc
    rw [if_neg (ne_of_mem_erase hc)]
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro ω h1 h2
    rw [Fintype.mem_piFinset] at h1 h2
    have e1 := h1 a
    have e2 := h2 a
    simp only [↓reduceIte, mem_singleton] at e1 e2
    exact hpq (e1.symm.trans e2)
theorem prod_erase_single {s N : ℕ} (a b : Fin s) (hab : a ≠ b) (x : ℕ) (f : Fin s → ℕ)
    (hf : ∀ c, c ≠ b → f c = N) (hfb : f b = x) :
    ∏ c ∈ univ.erase a, f c = x * N ^ (s - 2) := by
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  rw [← mul_prod_erase (univ.erase a) f hb, hfb]
  congr 1
  rw [prod_congr rfl (fun c hc => hf c (ne_of_mem_erase hc)), prod_const,
    card_erase_of_mem hb, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  congr 1
theorem card_filter_fst {r L : ℕ} (X : Finset (Fin r)) :
    (univ.filter (fun q : Fin r × Fin L => q.1 ∈ X)).card = X.card * L := by
  have : univ.filter (fun q : Fin r × Fin L => q.1 ∈ X) = X ×ˢ (univ : Finset (Fin L)) := by
    ext q; simp
  rw [this, card_product, card_univ, Fintype.card_fin]
theorem card_filter_prod {r L : ℕ} (P' : Fin r × Fin L → Prop) [DecidablePred P'] :
    (univ.filter P').card = ∑ i, (univ.filter (fun l : Fin L => P' (i, l))).card := by
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [card_filter]
theorem tourn_arcs {V : Type*} (S : Digraph V) (Q W : Finset V) (hS : IsTournamentOn S Q)
    (hW : W ⊆ Q) :
    2 * ((W ×ˢ W).filter (fun e => S.Adj e.1 e.2)).card = W.card * W.card - W.card := by
  rw [← offDiag_card]
  have hsplit : W.offDiag = ((W ×ˢ W).filter (fun e => S.Adj e.1 e.2)) ∪
      ((W ×ˢ W).filter (fun e => S.Adj e.2 e.1)) := by
    ext ⟨u, v⟩
    simp only [mem_offDiag, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨hu, hv, hne⟩
      rcases (hS.2 u (hW hu) v (hW hv) hne).1 with h | h
      · exact Or.inl ⟨⟨hu, hv⟩, h⟩
      · exact Or.inr ⟨⟨hu, hv⟩, h⟩
    · rintro (⟨⟨hu, hv⟩, h⟩ | ⟨⟨hu, hv⟩, h⟩)
      · refine ⟨hu, hv, fun he => ?_⟩
        subst he; exact hS.1 u (hW hu) h
      · refine ⟨hu, hv, fun he => ?_⟩
        subst he; exact hS.1 u (hW hu) h
  have hdisj : Disjoint ((W ×ˢ W).filter (fun e => S.Adj e.1 e.2))
      ((W ×ˢ W).filter (fun e => S.Adj e.2 e.1)) := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [mem_filter, mem_product] at h1 h2
    have hne : u ≠ v := by
      intro he; subst he; exact hS.1 u (hW h1.1.1) h1.2
    exact (hS.2 u (hW h1.1.1) v (hW h1.1.2) hne).2 ⟨h1.2, h2.2⟩
  have hswap : ((W ×ˢ W).filter (fun e => S.Adj e.2 e.1)).card =
      ((W ×ˢ W).filter (fun e => S.Adj e.1 e.2)).card := by
    apply card_bij (fun e _ => Prod.swap e)
    · rintro ⟨u, v⟩ h
      simp only [mem_filter, mem_product, Prod.swap] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro e _ e' _ h
      exact Prod.swap_injective h
    · rintro ⟨u, v⟩ h
      refine ⟨(v, u), ?_, rfl⟩
      simp only [mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  rw [hsplit, card_union_of_disjoint hdisj, hswap]
  ring
theorem sum_out_eq {V : Type*} (S : Digraph V) (W : Finset V) :
    ((W ×ˢ W).filter (fun e => S.Adj e.1 e.2)).card = ∑ v ∈ W, (W.filter (S.Adj v)).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro v _
  rw [card_filter]
theorem low_count {V : Type*} (S : Digraph V) (Q C : Finset V) (hS : IsTournamentOn S Q)
    (hC : C ⊆ Q) (x : ℝ) (hx : 1 ≤ x) :
    ((C.filter (fun v => ((C.filter (S.Adj v)).card : ℝ) < x)).card : ℝ) ≤ 3 * x := by
  set W := C.filter (fun v => ((C.filter (S.Adj v)).card : ℝ) < x) with hWdef
  have hWC : W ⊆ C := filter_subset _ _
  have h2 := tourn_arcs S Q W hS (hWC.trans hC)
  rw [sum_out_eq] at h2
  have hle : ∀ v ∈ W, ((W.filter (S.Adj v)).card : ℝ) < x := by
    intro v hv
    have h1 := (mem_filter.mp hv).2
    have hsub : (W.filter (S.Adj v)).card ≤ (C.filter (S.Adj v)).card :=
      card_le_card (filter_subset_filter _ hWC)
    exact lt_of_le_of_lt (by exact_mod_cast hsub) h1
  set t := W.card with ht
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0]; push_cast; linarith
  have hs : ((∑ v ∈ W, (W.filter (S.Adj v)).card : ℕ) : ℝ) < t * x := by
    push_cast
    calc ∑ v ∈ W, ((W.filter (S.Adj v)).card : ℝ) < ∑ _v ∈ W, x :=
          sum_lt_sum_of_nonempty (card_pos.mp hpos) hle
      _ = t * x := by rw [sum_const, nsmul_eq_mul]
  have h2' : (2 : ℝ) * ((∑ v ∈ W, (W.filter (S.Adj v)).card : ℕ) : ℝ) = t * t - t := by
    have hle' : t ≤ t * t := Nat.le_mul_self t
    have : ((2 * ∑ v ∈ W, (W.filter (S.Adj v)).card : ℕ) : ℝ) = ((t * t - t : ℕ) : ℝ) := by
      rw [h2]
    push_cast [Nat.cast_sub hle'] at this
    push_cast
    linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast hpos
  have : (t : ℝ) * t - t < 2 * (t * x) := by linarith
  have : (t : ℝ) - 1 < 2 * x := by
    by_contra hc
    push Not at hc
    nlinarith
  linarith
end L9Aux
namespace L9Aux
open AlmostKing.Query
theorem card_filter_prod2 {α β : Type*} [Fintype α] [Fintype β] (P' : α × β → Prop)
    [DecidablePred P'] :
    (univ.filter P').card = ∑ i, (univ.filter (fun l : β => P' (i, l))).card := by
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [card_filter]
theorem card_biUnion_le_real {ι β : Type*} [DecidableEq β] (t : Finset ι) (f : ι → Finset β)
    (c : ℝ) (h : ∀ i ∈ t, ((f i).card : ℝ) ≤ c) : ((t.biUnion f).card : ℝ) ≤ t.card * c := by
  calc ((t.biUnion f).card : ℝ) ≤ ((∑ i ∈ t, (f i).card : ℕ) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ = ∑ i ∈ t, ((f i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ t, c := sum_le_sum h
    _ = t.card * c := by rw [sum_const, nsmul_eq_mul]
theorem ord_miss {r : ℕ} (R : Digraph (Fin r)) :
    (univ.filter (fun e : Fin r × Fin r => e.1 ≠ e.2 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1)).card
      = 2 * missingPairs R := by
  unfold missingPairs
  have hsplit : univ.filter (fun e : Fin r × Fin r => e.1 ≠ e.2 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1)
      = univ.filter (fun e : Fin r × Fin r => e.1 < e.2 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1) ∪
        univ.filter (fun e : Fin r × Fin r => e.2 < e.1 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h, h1, h2⟩
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl ⟨h', h1, h2⟩
      · exact Or.inr ⟨h', h1, h2⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
      · exact ⟨ne_of_lt h, h1, h2⟩
      · exact ⟨ne_of_gt h, h1, h2⟩
  have hdisj : Disjoint
      (univ.filter (fun e : Fin r × Fin r => e.1 < e.2 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1))
      (univ.filter (fun e : Fin r × Fin r => e.2 < e.1 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1)) := by
    rw [disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hswap :
      (univ.filter (fun e : Fin r × Fin r => e.2 < e.1 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1)).card =
      (univ.filter (fun e : Fin r × Fin r => e.1 < e.2 ∧ ¬R.Adj e.1 e.2 ∧ ¬R.Adj e.2 e.1)).card := by
    apply card_bij (fun e _ => Prod.swap e)
    · rintro ⟨i, j⟩ h
      simp only [mem_filter, mem_univ, true_and, Prod.swap] at h ⊢
      exact ⟨h.1, h.2.2, h.2.1⟩
    · rintro e _ e' _ h
      exact Prod.swap_injective h
    · rintro ⟨i, j⟩ h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact ⟨h.1, h.2.2, h.2.1⟩
  rw [hsplit, card_union_of_disjoint hdisj, hswap]
  ring
theorem j_bound {r : ℕ} (R : Digraph (Fin r)) (I : Finset (Fin r)) (η τ : ℝ)
    (hmiss : (missingPairs R : ℝ) ≤ η * (r : ℝ) ^ 2) (hη : η ≤ τ ^ 2 / 8) (hτr : 2 ≤ τ * r)
    (hτ : 0 < τ) : ((I \ outNbhdSet R I).card : ℝ) ≤ τ * r := by
  set J := I \ outNbhdSet R I with hJdef
  let Dlt : Digraph (Fin r) := { Adj := fun i j => i < j }
  have hT : IsTournamentOn Dlt J :=
    ⟨fun v _ => lt_irrefl v, fun u _ v _ huv => ⟨lt_or_gt_of_ne huv, fun h => lt_asymm h.1 h.2⟩⟩
  have h2 := tourn_arcs Dlt J J hT subset_rfl
  obtain ⟨m, h2, hm⟩ : ∃ m : ℕ, 2 * m = J.card * J.card - J.card ∧ m ≤ missingPairs R := by
    refine ⟨_, h2, ?_⟩
    unfold missingPairs
    apply card_le_card
    rintro ⟨i, j⟩ h
    simp only [mem_filter, mem_product] at h
    have hi := h.1.1
    have hj := h.1.2
    rw [hJdef, mem_sdiff] at hi hj
    refine mem_filter.mpr ⟨mem_univ _, h.2, fun hij => hj.2 ((mem_outNbhdSet _ _ _).mpr
      ⟨i, hi.1, hij⟩), fun hji => hi.2 ((mem_outNbhdSet _ _ _).mpr ⟨j, hj.1, hji⟩)⟩
  by_contra hc
  push Not at hc
  set t := J.card with ht
  have hmr : (m : ℝ) ≤ η * r ^ 2 := le_trans (by exact_mod_cast hm) hmiss
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) < t := by linarith
    exact_mod_cast this.le
  have hle' : t ≤ t * t := Nat.le_mul_self t
  have h2r : (2 : ℝ) * m = (t : ℝ) * t - t := by
    have : ((2 * m : ℕ) : ℝ) = ((t * t - t : ℕ) : ℝ) := congrArg _ h2
    push_cast [Nat.cast_sub hle'] at this
    linarith
  have hr0 : (0 : ℝ) < τ * r := by linarith
  have hA : (τ * r) * (τ * r / 2) < (t : ℝ) * (t - 1) := by
    have h1 : τ * r / 2 < (t : ℝ) - 1 := by linarith
    have h3 : 0 < τ * r / 2 := by linarith
    calc (τ * r) * (τ * r / 2) < (t : ℝ) * (τ * r / 2) := by
          exact mul_lt_mul_of_pos_right hc h3
      _ ≤ (t : ℝ) * (t - 1) := by
          apply mul_le_mul_of_nonneg_left h1.le; linarith
  have hB : (t : ℝ) * (t - 1) ≤ 2 * (τ ^ 2 / 8) * r ^ 2 := by
    have : (t : ℝ) * (t - 1) = 2 * m := by rw [h2r]; ring
    rw [this]
    have : η * (r : ℝ) ^ 2 ≤ τ ^ 2 / 8 * r ^ 2 := by
      apply mul_le_mul_of_nonneg_right hη (by positivity)
    linarith
  nlinarith
section Rep
variable {V : Type} {r L : ℕ} (A : Fin r → Finset V)
  (hcard : ∀ i, (A i).card = L)
noncomputable def rep (p : Fin r × Fin L) : V :=
  ((A p.1).equivFin.symm (Fin.cast (hcard p.1).symm p.2) : V)
theorem rep_mem (p : Fin r × Fin L) : rep A hcard p ∈ A p.1 :=
  ((A p.1).equivFin.symm (Fin.cast (hcard p.1).symm p.2)).2
theorem rep_mem_court (p : Fin r × Fin L) : rep A hcard p ∈ courtUnion A :=
  (mem_courtUnion A _).mpr ⟨p.1, rep_mem A hcard p⟩
theorem rep_surj (i : Fin r) (v : V) (hv : v ∈ A i) : ∃ l : Fin L, rep A hcard (i, l) = v := by
  refine ⟨Fin.cast (hcard i) ((A i).equivFin ⟨v, hv⟩), ?_⟩
  simp [rep]
theorem rep_inj_same (i : Fin r) (l m : Fin L) (h : rep A hcard (i, l) = rep A hcard (i, m)) :
    l = m := by
  have h' : (A i).equivFin.symm (Fin.cast (hcard i).symm l) =
      (A i).equivFin.symm (Fin.cast (hcard i).symm m) := Subtype.ext h
  have := (A i).equivFin.symm.injective h'
  exact Fin.ext (by simpa [Fin.ext_iff] using this)
theorem rep_inj (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {p q : Fin r × Fin L}
    (h : rep A hcard p = rep A hcard q) : p = q := by
  obtain ⟨i, l⟩ := p
  obtain ⟨j, m⟩ := q
  by_cases hij : i = j
  · subst hij; rw [rep_inj_same A hcard i l m h]
  · exfalso
    have h1 := rep_mem A hcard (i, l)
    have h2 := rep_mem A hcard (j, m)
    rw [← h] at h2
    exact disjoint_left.mp (hdisj i j hij) h1 h2
theorem card_filter_rep (i : Fin r) (P' : V → Prop) [DecidablePred P'] :
    (univ.filter (fun l : Fin L => P' (rep A hcard (i, l)))).card = ((A i).filter P').card := by
  apply card_bij (fun l _ => rep A hcard (i, l))
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact ⟨rep_mem A hcard (i, l), hl⟩
  · intro l _ m _ h
    exact rep_inj_same A hcard i l m h
  · intro v hv
    simp only [mem_filter] at hv
    obtain ⟨l, hl⟩ := rep_surj A hcard i v hv.1
    exact ⟨l, by simp [hl, hv.2], hl⟩
end Rep
noncomputable def Bset {V : Type} [Fintype V] {r : ℕ} (R : Digraph (Fin r)) (S : Digraph V)
    (A : Fin r → Finset V) (η : ℝ) (L : ℕ) (w : V) : Finset (Fin r) :=
  univ \ (activeGroups S A η L w ∪ outNbhdSet R (activeGroups S A η L w))
end L9Aux
namespace L9Aux
open AlmostKing.Query
theorem key_count (τ η : ℝ) (s : ℕ) (hs2 : 2 ≤ s) (hsτ : (s : ℝ) * (1 - τ) ^ (s - 1) ≤ 1 / 4)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη0 : 0 < η) (hηs : η * (16 * (s : ℝ) ^ 2) ≤ 1)
    {V : Type} [Fintype V] (r L : ℕ) (R : Digraph (Fin r))
    (hr : 1 ≤ η * r) (hmiss : (missingPairs R : ℝ) ≤ η * (r : ℝ) ^ 2)
    (A : Fin r → Finset V)
    (hcard : ∀ i, (A i).card = L) (hL : 1 ≤ η * L)
    (S : Digraph V) (hS : IsTournamentOn S (courtUnion A))
    (hcon : ∀ w ∈ courtUnion A, τ * r ≤ ((Bset R S A η L w).card : ℝ)) :
    ∃ ω : Fin s → Fin r × Fin L,
      (∀ a, ∃ b, (ω b).1 ∈ Bset R S A η L (rep A hcard (ω a))) ∧
      (∀ a b, a ≠ b → (ω a).1 ≠ (ω b).1 ∧ (R.Adj (ω a).1 (ω b).1 ∨ R.Adj (ω b).1 (ω a).1)) ∧
      (∀ a, (ω a).1 ∈ activeGroups S A η L (rep A hcard (ω a))) ∧
      (∀ a b, a ≠ b → S.Adj (rep A hcard (ω a)) (rep A hcard (ω b)) →
        (ω b).1 ∈ activeGroups S A η L (rep A hcard (ω a))) := by
  set rp := rep A hcard with hrp
  set I := fun w => activeGroups S A η L w with hI
  have hrpos : (0 : ℝ) < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hr; simp at hr; linarith
    · exact_mod_cast h
  have hLpos : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hL; simp at hL; linarith
    · exact_mod_cast h
  set N : ℕ := r * L with hN
  have hNR : (N : ℝ) = r * L := by rw [hN]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by rw [hNR]; positivity
  have hcardP : (univ : Finset (Fin r × Fin L)).card = N := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs1 : 1 ≤ s := by omega
  have hNs1 : (N : ℝ) ^ s = N * N ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hNs2 : (N : ℝ) ^ s = N ^ 2 * N ^ (s - 2) := by
    rw [← pow_add]; congr 1; omega
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  let U1 : Finset (Fin r × Fin L) := univ.filter (fun p => p.1 ∉ Bset R S A η L (rp p))
  let F : Fin r × Fin L → Finset (Fin r × Fin L) := fun p =>
    univ.filter (fun q => q.1 ∈ univ \ Bset R S A η L (rp p))
  let E1 : Fin s → Finset (Fin s → Fin r × Fin L) := fun a => ecoord a U1 (fun _ => F)
  let Mi : Fin r → Finset (Fin r) := fun i =>
    univ.filter (fun j => i = j ∨ (¬R.Adj i j ∧ ¬R.Adj j i))
  let M : Fin r × Fin L → Finset (Fin r × Fin L) := fun p => univ.filter (fun q => q.1 ∈ Mi p.1)
  let E2 : Fin s × Fin s → Finset (Fin s → Fin r × Fin L) := fun e =>
    ecoord e.1 univ (fun c p => if c = e.2 then M p else univ)
  let U3 : Finset (Fin r × Fin L) := univ.filter (fun p => p.1 ∉ I (rp p))
  let E3 : Fin s → Finset (Fin s → Fin r × Fin L) := fun a => ecoord a U3 (fun _ _ => univ)
  let N4 : Fin r × Fin L → Finset (Fin r × Fin L) := fun p =>
    univ.filter (fun q => S.Adj (rp p) (rp q) ∧ q.1 ∉ I (rp p))
  let E4 : Fin s × Fin s → Finset (Fin s → Fin r × Fin L) := fun e =>
    ecoord e.1 univ (fun c p => if c = e.2 then N4 p else univ)
  let Off : Finset (Fin s × Fin s) := univ.filter (fun e => e.1 ≠ e.2)
  have hOff : (Off.card : ℝ) ≤ (s : ℝ) ^ 2 := by
    have : Off.card ≤ s * s := by
      calc Off.card ≤ (univ : Finset (Fin s × Fin s)).card := card_le_card (filter_subset _ _)
        _ = s * s := by simp
    calc (Off.card : ℝ) ≤ ((s * s : ℕ) : ℝ) := by exact_mod_cast this
      _ = (s : ℝ) ^ 2 := by push_cast; ring
  have B1 : ∀ a ∈ (univ : Finset (Fin s)), ((E1 a).card : ℝ) ≤ (1 - τ) ^ (s - 1) * N ^ s := by
    intro a _
    have hc : (E1 a).card = ∑ p ∈ U1, (F p).card ^ (s - 1) := by
      simp only [E1]
      rw [card_ecoord]
      apply sum_congr rfl
      intro p _
      rw [prod_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    have hF : ∀ p, ((F p).card : ℝ) ≤ (1 - τ) * N := by
      intro p
      simp only [F]
      rw [card_filter_fst]
      have hBc := hcon (rp p) (rep_mem_court A hcard p)
      have h3 : (univ \ Bset R S A η L (rp p)).card + (Bset R S A η L (rp p)).card = r := by
        rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
      have h4 : ((univ \ Bset R S A η L (rp p)).card : ℝ) = r - (Bset R S A η L (rp p)).card := by
        have : (((univ \ Bset R S A η L (rp p)).card + (Bset R S A η L (rp p)).card : ℕ) : ℝ)
            = (r : ℝ) := by exact_mod_cast h3
        push_cast at this; linarith
      push_cast
      rw [h4, hNR]
      have : (r : ℝ) - (Bset R S A η L (rp p)).card ≤ (1 - τ) * r := by linarith
      nlinarith
    rw [hc]
    push_cast
    calc ∑ p ∈ U1, ((F p).card : ℝ) ^ (s - 1) ≤ ∑ _p ∈ U1, ((1 - τ) * N) ^ (s - 1) := by
          apply sum_le_sum; intro p _
          exact pow_le_pow_left₀ (by positivity) (hF p) _
      _ ≤ ∑ _p ∈ (univ : Finset (Fin r × Fin L)), ((1 - τ) * N) ^ (s - 1) := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro _ _ _
          have : 0 ≤ 1 - τ := by linarith
          positivity
      _ = (1 - τ) ^ (s - 1) * N ^ s := by
          rw [sum_const, hcardP, nsmul_eq_mul, mul_pow, hNs1]; ring
  have hηr2 : (r : ℝ) ≤ η * r ^ 2 := by nlinarith
  have B2 : ∀ e ∈ Off, ((E2 e).card : ℝ) ≤ 3 * η * N ^ s := by
    intro e he
    have hab : e.1 ≠ e.2 := (mem_filter.mp he).2
    have hc : (E2 e).card = ∑ p, (M p).card * N ^ (s - 2) := by
      simp only [E2]
      rw [card_ecoord]
      apply sum_congr rfl
      intro p _
      apply prod_erase_single e.1 e.2 hab
      · intro c hc; simp only [if_neg hc]; exact hcardP
      · simp only [↓reduceIte]
    have hMp : ∀ p, (M p).card = (Mi p.1).card * L := by
      intro p; simp only [M]; rw [card_filter_fst]
    have hMi : ∀ i, (Mi i).card ≤ (univ.filter (fun j => i ≠ j ∧ ¬R.Adj i j ∧ ¬R.Adj j i)).card + 1 := by
      intro i
      calc (Mi i).card ≤ (insert i (univ.filter (fun j => i ≠ j ∧ ¬R.Adj i j ∧ ¬R.Adj j i))).card := by
            apply card_le_card
            intro j hj
            simp only [Mi, mem_filter, mem_univ, true_and] at hj
            rw [mem_insert, mem_filter]
            by_cases hij : i = j
            · exact Or.inl hij.symm
            · right; exact ⟨mem_univ _, hij, hj.resolve_left hij⟩
        _ ≤ _ := card_insert_le _ _
    have hsumMi : ∑ i, (Mi i).card ≤ 2 * missingPairs R + r := by
      calc ∑ i, (Mi i).card ≤ ∑ i, ((univ.filter (fun j => i ≠ j ∧ ¬R.Adj i j ∧ ¬R.Adj j i)).card + 1) :=
            sum_le_sum (fun i _ => hMi i)
        _ = 2 * missingPairs R + r := by
            rw [sum_add_distrib, ← ord_miss R, card_filter_prod2]
            simp
    have hsumM : ∑ p, (M p).card = L * L * ∑ i, (Mi i).card := by
      simp only [hMp]
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [hc, ← sum_mul, hsumM]
    have h5 : ((∑ i, (Mi i).card : ℕ) : ℝ) ≤ 2 * (η * r ^ 2) + η * r ^ 2 := by
      have : ((∑ i, (Mi i).card : ℕ) : ℝ) ≤ ((2 * missingPairs R + r : ℕ) : ℝ) := by
        exact_mod_cast hsumMi
      push_cast at this ⊢
      linarith
    push_cast
    rw [hNs2, hNR]
    have hN2 : (0 : ℝ) ≤ ((r : ℝ) * L) ^ (s - 2) := by positivity
    have : (L : ℝ) * L * ∑ i, ((Mi i).card : ℝ) ≤ 3 * η * ((r : ℝ) * L) ^ 2 := by
      have hh : ∑ i, ((Mi i).card : ℝ) ≤ 3 * η * r ^ 2 := by push_cast at h5; linarith
      calc (L : ℝ) * L * ∑ i, ((Mi i).card : ℝ) ≤ L * L * (3 * η * r ^ 2) := by
            apply mul_le_mul_of_nonneg_left hh; positivity
        _ = 3 * η * ((r : ℝ) * L) ^ 2 := by ring
    calc (L : ℝ) * L * (∑ i, ((Mi i).card : ℝ)) * ((r : ℝ) * L) ^ (s - 2)
        ≤ 3 * η * ((r : ℝ) * L) ^ 2 * ((r : ℝ) * L) ^ (s - 2) :=
          mul_le_mul_of_nonneg_right this hN2
      _ = 3 * η * (((r : ℝ) * L) ^ 2 * ((r : ℝ) * L) ^ (s - 2)) := by ring
  have B3 : ∀ a ∈ (univ : Finset (Fin s)), ((E3 a).card : ℝ) ≤ 3 * η * N ^ s := by
    intro a _
    have hc : (E3 a).card = U3.card * N ^ (s - 1) := by
      simp only [E3]
      rw [card_ecoord, ← sum_const_nat (m := N ^ (s - 1))]
      intro p _
      rw [prod_const, card_univ, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : U3.card = ∑ i, ((A i).filter (fun v => i ∉ I v)).card := by
      simp only [U3]
      rw [card_filter_prod]
      apply sum_congr rfl
      intro i _
      exact card_filter_rep A hcard i (fun v => i ∉ I v)
    have h2 : ∀ i, (((A i).filter (fun v => i ∉ I v)).card : ℝ) ≤ 3 * (η * L) := by
      intro i
      have hsub : A i ⊆ courtUnion A := fun v hv => (mem_courtUnion A v).mpr ⟨i, hv⟩
      have := low_count S (courtUnion A) (A i) hS hsub (η * L) hL
      have e : (A i).filter (fun v => i ∉ I v) =
          (A i).filter (fun v => (((A i).filter (S.Adj v)).card : ℝ) < η * L) :=
        filter_congr (fun v _ => not_mem_activeGroups S A η L v i)
      rw [e]; exact this
    have hU3 : (U3.card : ℝ) ≤ 3 * η * N := by
      rw [h1]; push_cast
      calc ∑ i, (((A i).filter (fun v => i ∉ I v)).card : ℝ) ≤ ∑ _i : Fin r, 3 * (η * L) :=
            sum_le_sum (fun i _ => h2 i)
        _ = 3 * η * N := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hNR]; ring
    rw [hc]; push_cast
    rw [hNs1]
    have : (0 : ℝ) ≤ (N : ℝ) ^ (s - 1) := by positivity
    calc (U3.card : ℝ) * N ^ (s - 1) ≤ 3 * η * N * N ^ (s - 1) :=
          mul_le_mul_of_nonneg_right hU3 this
      _ = 3 * η * (N * N ^ (s - 1)) := by ring
  have B4 : ∀ e ∈ Off, ((E4 e).card : ℝ) ≤ η * N ^ s := by
    intro e he
    have hab : e.1 ≠ e.2 := (mem_filter.mp he).2
    have hc : (E4 e).card = ∑ p, (N4 p).card * N ^ (s - 2) := by
      simp only [E4]
      rw [card_ecoord]
      apply sum_congr rfl
      intro p _
      apply prod_erase_single e.1 e.2 hab
      · intro c hc; simp only [if_neg hc]; exact hcardP
      · simp only [↓reduceIte]
    have hN4 : ∀ p, ((N4 p).card : ℝ) ≤ r * (η * L) := by
      intro p
      have h1 : (N4 p).card = ∑ j, (univ.filter
          (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card := by
        simp only [N4]; rw [card_filter_prod]
      have h2 : ∀ j, ((univ.filter
          (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card : ℝ) ≤ η * L := by
        intro j
        by_cases hj : j ∈ I (rp p)
        · have : (univ.filter
              (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card = 0 :=
            card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun l _ h => h.2 hj))
          rw [this]; push_cast; linarith
        · have hle : (univ.filter
              (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card ≤
              (univ.filter (fun l : Fin L => S.Adj (rp p) (rp (j, l)))).card :=
            card_le_card (fun l hl => by
              simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl.1)
          rw [card_filter_rep A hcard j (S.Adj (rp p))] at hle
          have := (not_mem_activeGroups S A η L (rp p) j).mp hj
          have hle' : ((univ.filter
              (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card : ℝ) ≤
              ((A j).filter (S.Adj (rp p))).card := by exact_mod_cast hle
          linarith
      rw [h1]; push_cast
      calc ∑ j, ((univ.filter
            (fun l : Fin L => S.Adj (rp p) (rp (j, l)) ∧ j ∉ I (rp p))).card : ℝ)
          ≤ ∑ _j : Fin r, η * L := sum_le_sum (fun j _ => h2 j)
        _ = r * (η * L) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc, ← sum_mul]
    push_cast
    have hs4 : ∑ p, ((N4 p).card : ℝ) ≤ η * N ^ 2 := by
      calc ∑ p, ((N4 p).card : ℝ) ≤ ∑ _p : Fin r × Fin L, r * (η * L) :=
            sum_le_sum (fun p _ => hN4 p)
        _ = η * N ^ 2 := by
            rw [sum_const, hcardP, nsmul_eq_mul, hNR]; ring
    rw [hNs2]
    have : (0 : ℝ) ≤ (N : ℝ) ^ (s - 2) := by positivity
    calc (∑ p, ((N4 p).card : ℝ)) * N ^ (s - 2) ≤ η * N ^ 2 * N ^ (s - 2) :=
          mul_le_mul_of_nonneg_right hs4 this
      _ = η * (N ^ 2 * N ^ (s - 2)) := by ring
  let Big := ((univ : Finset (Fin s)).biUnion E1 ∪ Off.biUnion E2) ∪
    ((univ : Finset (Fin s)).biUnion E3 ∪ Off.biUnion E4)
  have hX : (0 : ℝ) < (N : ℝ) ^ s := by positivity
  have hBig : (Big.card : ℝ) < (N : ℝ) ^ s := by
    have c1 := card_biUnion_le_real univ E1 _ B1
    have c2 := card_biUnion_le_real Off E2 _ B2
    have c3 := card_biUnion_le_real univ E3 _ B3
    have c4 := card_biUnion_le_real Off E4 _ B4
    have hu : Big.card ≤ ((univ : Finset (Fin s)).biUnion E1).card + (Off.biUnion E2).card +
        (((univ : Finset (Fin s)).biUnion E3).card + (Off.biUnion E4).card) := by
      calc Big.card ≤ ((univ : Finset (Fin s)).biUnion E1 ∪ Off.biUnion E2).card +
            ((univ : Finset (Fin s)).biUnion E3 ∪ Off.biUnion E4).card := card_union_le _ _
        _ ≤ _ := add_le_add (card_union_le _ _) (card_union_le _ _)
    have hu' : (Big.card : ℝ) ≤ (((univ : Finset (Fin s)).biUnion E1).card : ℝ) +
        (Off.biUnion E2).card + ((((univ : Finset (Fin s)).biUnion E3).card : ℝ) +
        (Off.biUnion E4).card) := by exact_mod_cast hu
    rw [card_univ, Fintype.card_fin] at c1 c3
    set X := (N : ℝ) ^ s
    have hsη : η * (s : ℝ) ^ 2 ≤ 1 / 16 := by nlinarith
    have hsη' : η * (s : ℝ) ≤ 1 / 16 := by nlinarith
    have e1 : (s : ℝ) * ((1 - τ) ^ (s - 1) * X) ≤ X / 4 := by
      calc (s : ℝ) * ((1 - τ) ^ (s - 1) * X) = ((s : ℝ) * (1 - τ) ^ (s - 1)) * X := by ring
        _ ≤ 1 / 4 * X := mul_le_mul_of_nonneg_right hsτ hX.le
        _ = X / 4 := by ring
    have e2 : (Off.card : ℝ) * (3 * η * X) ≤ 3 / 16 * X := by
      calc (Off.card : ℝ) * (3 * η * X) ≤ (s : ℝ) ^ 2 * (3 * η * X) :=
            mul_le_mul_of_nonneg_right hOff (by positivity)
        _ = 3 * (η * (s : ℝ) ^ 2) * X := by ring
        _ ≤ 3 * (1 / 16) * X := by gcongr
        _ = 3 / 16 * X := by ring
    have e3 : (s : ℝ) * (3 * η * X) ≤ 3 / 16 * X := by
      calc (s : ℝ) * (3 * η * X) = 3 * (η * s) * X := by ring
        _ ≤ 3 * (1 / 16) * X := by gcongr
        _ = 3 / 16 * X := by ring
    have e4 : (Off.card : ℝ) * (η * X) ≤ 1 / 16 * X := by
      calc (Off.card : ℝ) * (η * X) ≤ (s : ℝ) ^ 2 * (η * X) :=
            mul_le_mul_of_nonneg_right hOff (by positivity)
        _ = (η * (s : ℝ) ^ 2) * X := by ring
        _ ≤ 1 / 16 * X := by gcongr
    linarith
  by_contra hno
  have hsub : (univ : Finset (Fin s → Fin r × Fin L)) ⊆ Big := by
    intro ω _
    by_contra hω
    apply hno
    refine ⟨ω, ?_, ?_, ?_, ?_⟩
    · intro a
      by_contra h
      push Not at h
      apply hω
      refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩))
      rw [mem_ecoord]
      refine ⟨mem_filter.mpr ⟨mem_univ _, h a⟩, fun c _ => ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _, h c⟩⟩
    · intro a b hab
      by_contra h
      apply hω
      refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩, ?_⟩))
      rw [mem_ecoord]
      refine ⟨mem_univ _, fun c _ => ?_⟩
      dsimp only
      split_ifs with hcb
      · subst hcb
        simp only [M, Mi, mem_filter, mem_univ, true_and]
        by_contra h'
        apply h
        refine ⟨fun e => h' (Or.inl e), ?_⟩
        by_contra hxy
        push Not at hxy
        exact h' (Or.inr hxy)
      · exact mem_univ _
    · intro a
      by_contra h
      apply hω
      refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩))
      rw [mem_ecoord]
      exact ⟨mem_filter.mpr ⟨mem_univ _, h⟩, fun c _ => mem_univ _⟩
    · intro a b hab hadj
      by_contra h
      apply hω
      refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩, ?_⟩))
      rw [mem_ecoord]
      refine ⟨mem_univ _, fun c _ => ?_⟩
      dsimp only
      split_ifs with hcb
      · subst hcb
        exact mem_filter.mpr ⟨mem_univ _, hadj, h⟩
      · exact mem_univ _
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at this
  have : ((N : ℝ) ^ s) ≤ Big.card := by
    rw [hN]; push_cast; exact_mod_cast this
  linarith
end L9Aux
namespace L9Aux
open AlmostKing.Query
theorem core (τ η : ℝ) (s : ℕ) (hs2 : 2 ≤ s) (hsτ : (s : ℝ) * (1 - τ) ^ (s - 1) ≤ 1 / 4)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη0 : 0 < η) (hηs : η * (16 * (s : ℝ) ^ 2) ≤ 1)
    {V : Type} [Fintype V] (r L : ℕ) (R : Digraph (Fin r)) (hR : IsOriented R)
    (hr : 1 ≤ η * r) (hmiss : (missingPairs R : ℝ) ≤ η * (r : ℝ) ^ 2)
    (A : Fin r → Finset V) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcard : ∀ i, (A i).card = L) (hL : 1 ≤ η * L)
    (S : Digraph V) (hS : IsTournamentOn S (courtUnion A)) :
    ∃ w ∈ courtUnion A, ((Bset R S A η L w).card : ℝ) < τ * r := by
  by_contra hcon
  push Not at hcon
  set rp := rep A hcard with hrp
  set I := fun w => activeGroups S A η L w with hI
  have key : ∃ ω : Fin s → Fin r × Fin L,
      (∀ a, ∃ b, (ω b).1 ∈ Bset R S A η L (rp (ω a))) ∧
      (∀ a b, a ≠ b → (ω a).1 ≠ (ω b).1 ∧ (R.Adj (ω a).1 (ω b).1 ∨ R.Adj (ω b).1 (ω a).1)) ∧
      (∀ a, (ω a).1 ∈ I (rp (ω a))) ∧
      (∀ a b, a ≠ b → S.Adj (rp (ω a)) (rp (ω b)) → (ω b).1 ∈ I (rp (ω a))) :=
    key_count τ η s hs2 hsτ hτ0 hτ1 hη0 hηs r L R hr hmiss A hcard hL S hS hcon
  obtain ⟨ω, hG1, hG2, hG3, hG4⟩ := key
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  let T1 : Digraph (Fin s) := { Adj := fun a b => S.Adj (rp (ω a)) (rp (ω b)) }
  let T2 : Digraph (Fin s) := { Adj := fun a b => R.Adj (ω a).1 (ω b).1 }
  have hne : ∀ a b, a ≠ b → rp (ω a) ≠ rp (ω b) := fun a b hab h =>
    (hG2 a b hab).1 (congrArg Prod.fst (rep_inj A hcard hdisj h))
  have h1 : IsTournament T1 := ⟨fun a => hS.1 _ (rep_mem_court A hcard _),
    fun a b hab => hS.2 _ (rep_mem_court A hcard _) _ (rep_mem_court A hcard _) (hne a b hab)⟩
  have h2 : IsTournament T2 := ⟨fun a => hR.1 _,
    fun a b hab => ⟨(hG2 a b hab).2, fun h => hR.2 _ _ h.1 h.2⟩⟩
  obtain ⟨v, hv⟩ := AlmostKing.Query.lemma_14 T1 T2 h1 h2
  obtain ⟨b, hb⟩ := hG1 v
  have hbB : (ω b).1 ∉ I (rp (ω v)) ∧ (ω b).1 ∉ outNbhdSet R (I (rp (ω v))) := by
    unfold Bset at hb
    rw [mem_sdiff, mem_union] at hb
    push Not at hb
    exact hb.2
  rcases hv b with h | h | h | ⟨z, hz1, hz2⟩
  · subst h; exact hbB.1 (hG3 b)
  · refine hbB.1 (hG4 v b (fun e => ?_) h)
    subst e; exact hS.1 _ (rep_mem_court A hcard _) h
  · exact hbB.2 ((mem_outNbhdSet _ _ _).mpr ⟨(ω v).1, hG3 v, h⟩)
  · have hz : (ω z).1 ∈ I (rp (ω v)) := by
      by_cases hvz : v = z
      · subst hvz; exact hG3 v
      · exact hG4 v z hvz hz1
    exact hbB.2 ((mem_outNbhdSet _ _ _).mpr ⟨(ω z).1, hz, hz2⟩)
end L9Aux
namespace L9Aux
theorem exists_s (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ s : ℕ, 2 ≤ s ∧ (s : ℝ) * (1 - τ) ^ (s - 1) ≤ 1 / 4 := by
  have ht := tendsto_self_mul_const_pow_of_lt_one (r := 1 - τ) (by linarith) (by linarith)
  have hpos : (0 : ℝ) < (1 - τ) / 4 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨N + 2, by omega, ?_⟩
  have h := hN (N + 2) (by omega)
  have e : (1 - τ) ^ (N + 2) = (1 - τ) ^ (N + 2 - 1) * (1 - τ) := by
    rw [← pow_succ]; congr 1
  rw [e] at h
  have h1 : 0 < 1 - τ := by linarith
  have : ((N + 2 : ℕ) : ℝ) * (1 - τ) ^ (N + 2 - 1) * (1 - τ) < 1 / 4 * (1 - τ) := by
    push_cast at h ⊢; linarith
  have := lt_of_mul_lt_mul_right this h1.le
  linarith
end L9Aux
open AlmostKing.Query in
theorem solution : ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∃ η : ℝ, 0 < η ∧ η ≤ min τ ((1 : ℝ) / 16) ∧
    ∀ (V : Type) [Fintype V] (r L : ℕ) (R : Digraph (Fin r)),
      IsOriented R → ⌈1 / η⌉₊ ≤ r →
      (missingPairs R : ℝ) ≤ η * (r : ℝ)^2 →
    ∀ A : Fin r → Finset V,
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i, (A i).card = L) → 1 / η ≤ (L : ℝ) →
    ∀ S : Digraph V, IsTournamentOn S (courtUnion A) →
      ∃ w ∈ courtUnion A,
        (1 - 2 * τ) * r ≤ (outNbhdSet R (activeGroups S A η L w)).card := by
  intro τ hτ hτ1
  obtain ⟨s, hs2, hsτ⟩ := L9Aux.exists_s τ hτ hτ1
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  set η := min (τ ^ 2 / 8) (1 / (16 * (s : ℝ) ^ 2)) with hηdef
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ τ ^ 2 / 8 := min_le_left _ _
  have hη2 : η ≤ 1 / (16 * (s : ℝ) ^ 2) := min_le_right _ _
  have hηs : η * (16 * (s : ℝ) ^ 2) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη2; exact hη2
  refine ⟨η, hη0, le_min (by nlinarith) (by nlinarith), ?_⟩
  intro V _ r L R hR hr hmiss A hdisj hcard hL S hS
  have hr' : 1 / η ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hηr : 1 ≤ η * r := by
    rw [div_le_iff₀ hη0] at hr'; linarith
  have hηL : 1 ≤ η * L := by
    rw [div_le_iff₀ hη0] at hL; linarith
  obtain ⟨w, hw, hB⟩ := L9Aux.core τ η s hs2 hsτ hτ hτ1 hη0 hηs r L R hR hηr hmiss A hdisj
    hcard hηL S hS
  refine ⟨w, hw, ?_⟩
  set I := activeGroups S A η L w with hIdef
  set Nn := outNbhdSet R I with hNn
  have hτr : 2 ≤ τ * r := by
    have h8 : 8 ≤ τ ^ 2 * r := by
      have := mul_le_mul_of_nonneg_left hη1 (show (0 : ℝ) ≤ r by positivity)
      nlinarith
    nlinarith
  have hJ : ((I \ Nn).card : ℝ) ≤ τ * r := L9Aux.j_bound R I η τ hmiss hη1 hτr hτ
  have hcov : (Finset.univ : Finset (Fin r)) ⊆ Nn ∪ (L9Aux.Bset R S A η L w ∪ (I \ Nn)) := by
    intro j _
    by_cases hj : j ∈ Nn
    · exact Finset.mem_union_left _ hj
    · by_cases hjI : j ∈ I
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjI, hj⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        unfold L9Aux.Bset
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨Finset.mem_univ _, fun h => h.elim hjI hj⟩
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le Nn (L9Aux.Bset R S A η L w ∪ (I \ Nn))
  have h3 := Finset.card_union_le (L9Aux.Bset R S A η L w) (I \ Nn)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have : (r : ℝ) ≤ Nn.card + ((L9Aux.Bset R S A η L w).card + (I \ Nn).card) := by
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
  linarith
