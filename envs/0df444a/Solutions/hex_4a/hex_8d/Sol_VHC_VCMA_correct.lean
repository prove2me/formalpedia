-- Prove2me | solution 1 for VHC.VCMA.correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:28:16.255326+00:00
-- url     : https://prove2.me/submissions/039aff3b-cc24-4677-927d-32a7c09766fd

import Definitions.hex_52.hex_31.Def_VHC_VCMA

namespace VHC.VCMA
open BudgetCoreExchange

section inj
variable {n m : ℕ}

lemma toNat_inj {b b' : Bool} : b.toNat = b'.toNat ↔ b = b' := by
  cases b <;> cases b' <;> simp

lemma varCode_inj {v v' : Fin n ⊕ Fin m} : varCode v = varCode v' ↔ v = v' := by
  cases v <;> cases v' <;> simp [varCode, Nat.pair_eq_pair, Fin.ext_iff]

@[simp] lemma litV_inj {v v' : Fin n ⊕ Fin m} {b b' : Bool} :
    litV v b = litV v' b' ↔ v = v' ∧ b = b' := by
  simp [litV, Nat.pair_eq_pair, varCode_inj, toNat_inj]

@[simp] lemma cV_inj {a l a' l' : ℕ} : cV a l = cV a' l' ↔ a = a' ∧ l = l' := by
  simp [cV, Nat.pair_eq_pair]
@[simp] lemma dV_inj {a a' : ℕ} : dV a = dV a' ↔ a = a' := by simp [dV, Nat.pair_eq_pair]
@[simp] lemma primeV_inj {i i' : ℕ} {b b' : Bool} : primeV i b = primeV i' b' ↔ i = i' ∧ b = b' := by
  simp [primeV, Nat.pair_eq_pair, toNat_inj]

@[simp] lemma litV_ne_hat (v : Fin n ⊕ Fin m) (b : Bool) : litV v b ≠ hatV := by
  simp [litV, hatV, Nat.pair_eq_pair]
@[simp] lemma litV_ne_dV (v : Fin n ⊕ Fin m) (b : Bool) (a : ℕ) : litV v b ≠ dV a := by
  simp [litV, dV, Nat.pair_eq_pair]
@[simp] lemma litV_ne_cV (v : Fin n ⊕ Fin m) (b : Bool) (a l : ℕ) : litV v b ≠ cV a l := by
  simp [litV, cV, Nat.pair_eq_pair]
@[simp] lemma litV_ne_primeV (v : Fin n ⊕ Fin m) (b b' : Bool) (i : ℕ) : litV v b ≠ primeV i b' := by
  simp [litV, primeV, Nat.pair_eq_pair]
@[simp] lemma hat_ne_dV (a : ℕ) : hatV ≠ dV a := by simp [hatV, dV, Nat.pair_eq_pair]
@[simp] lemma hat_ne_cV (a l : ℕ) : hatV ≠ cV a l := by simp [hatV, cV, Nat.pair_eq_pair]
@[simp] lemma hat_ne_primeV (i : ℕ) (b : Bool) : hatV ≠ primeV i b := by
  simp [hatV, primeV, Nat.pair_eq_pair]
@[simp] lemma dV_ne_cV (a a' l : ℕ) : dV a ≠ cV a' l := by simp [dV, cV, Nat.pair_eq_pair]
@[simp] lemma dV_ne_primeV (a i : ℕ) (b : Bool) : dV a ≠ primeV i b := by
  simp [dV, primeV, Nat.pair_eq_pair]
@[simp] lemma cV_ne_primeV (a l i : ℕ) (b : Bool) : cV a l ≠ primeV i b := by
  simp [cV, primeV, Nat.pair_eq_pair]

end inj

variable (ϕ : DNF)

lemma mem_vars (v : Fin ϕ.n ⊕ Fin ϕ.m) : v ∈ vars ϕ := by
  cases v <;> simp [vars]

lemma litV_mem_mainV (v : Fin ϕ.n ⊕ Fin ϕ.m) (b : Bool) : litV v b ∈ mainV ϕ := by
  simp only [mainV, List.mem_append, List.mem_flatMap]
  left; left; exact ⟨v, mem_vars ϕ v, by cases b <;> simp⟩

lemma hat_mem_mainV : hatV ∈ mainV ϕ := by simp [mainV]

lemma gadget_sub_mainV (a : Fin ϕ.terms.length) {x : ℕ} (hx : x ∈ gadgetV ϕ a) : x ∈ mainV ϕ := by
  simp only [mainV, List.mem_append, List.mem_flatMap]
  right; exact ⟨a, List.mem_finRange a, hx⟩

lemma dV_mem_gadget (a : Fin ϕ.terms.length) : dV a ∈ gadgetV ϕ a := by simp [gadgetV]

lemma cV_mem_gadget (a : Fin ϕ.terms.length) {l : ℕ} (hl : l < (term ϕ a).length) :
    cV a l ∈ gadgetV ϕ a := by
  simp [gadgetV, hl]

lemma mem_gadget {a : Fin ϕ.terms.length} {x : ℕ} :
    x ∈ gadgetV ϕ a ↔ x = dV a ∨ ∃ l < (term ϕ a).length, x = cV a l := by
  simp [gadgetV, eq_comm]

lemma gadget_nodup (a : Fin ϕ.terms.length) : (gadgetV ϕ a).Nodup := by
  simp only [gadgetV, List.nodup_cons, List.mem_map, List.mem_range, not_exists, not_and]
  refine ⟨fun l _ h => dV_ne_cV _ _ _ h.symm, ?_⟩
  exact (List.nodup_range).map (fun x y h => by simpa using h)

lemma gadget_card (a : Fin ϕ.terms.length) :
    (gadgetV ϕ a).toFinset.card = (term ϕ a).length + 1 := by
  rw [List.toFinset_card_of_nodup (gadget_nodup ϕ a)]; simp [gadgetV]

lemma primeV_mem_primes (i : Fin ϕ.n) (b : Bool) : primeV i b ∈ primes ϕ := by
  simp only [primes, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, by cases b <;> simp⟩

lemma mem_primes {x : ℕ} : x ∈ primes ϕ ↔ ∃ i : Fin ϕ.n, ∃ b, x = primeV i b := by
  simp only [primes, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, h | h⟩ <;> exact ⟨i, _, h⟩
  · rintro ⟨i, b, rfl⟩; exact ⟨i, by cases b <;> simp⟩

lemma mem_mainV {x : ℕ} : x ∈ mainV ϕ ↔
    (∃ v b, x = litV (n := ϕ.n) (m := ϕ.m) v b) ∨ x = hatV ∨
      ∃ a : Fin ϕ.terms.length, x ∈ gadgetV ϕ a := by
  simp only [mainV, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_finRange, true_and]
  constructor
  · rintro ((⟨v, -, h | h⟩ | h) | ⟨a, h⟩)
    · exact Or.inl ⟨v, true, h⟩
    · exact Or.inl ⟨v, false, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, h⟩)
  · rintro (⟨v, b, rfl⟩ | h | ⟨a, h⟩)
    · exact Or.inl (Or.inl ⟨v, mem_vars ϕ v, by cases b <;> simp⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨a, h⟩

lemma primeV_not_mem_mainV (i : ℕ) (b : Bool) : primeV i b ∉ mainV ϕ := by
  rw [mem_mainV]
  rintro (⟨v, b', h⟩ | h | ⟨a, h⟩)
  · exact litV_ne_primeV v b' b i h.symm
  · exact hat_ne_primeV i b h.symm
  · rcases (mem_gadget ϕ).1 h with h | ⟨l, -, h⟩
    · exact dV_ne_primeV _ _ _ h.symm
    · exact cV_ne_primeV _ _ _ _ h.symm

/-! ### Edges -/

lemma litEdge_mem (v : Fin ϕ.n ⊕ Fin ϕ.m) : (litV v true, litV v false) ∈ edges ϕ := by
  simp only [edges, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨v, mem_vars ϕ v, rfl⟩)

lemma primeEdge_mem (i : Fin ϕ.n) (b : Bool) :
    (primeV i b, litV (Sum.inl i : Fin ϕ.n ⊕ Fin ϕ.m) b) ∈ edges ϕ := by
  simp only [edges, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨i, List.mem_finRange i, by cases b <;> simp⟩)

lemma gadgetE_sub (a : Fin ϕ.terms.length) {e : ℕ × ℕ} (he : e ∈ gadgetE ϕ a) : e ∈ edges ϕ := by
  simp only [edges, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨a, List.mem_finRange a, he⟩

lemma dhatEdge_mem (a : Fin ϕ.terms.length) : (dV a, hatV) ∈ edges ϕ :=
  gadgetE_sub ϕ a (by simp [gadgetE])

lemma cdEdge_mem (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length) :
    (cV a l, dV a) ∈ edges ϕ := by
  apply gadgetE_sub ϕ a
  simp only [gadgetE, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨l, List.mem_finRange l, Or.inl rfl⟩

lemma clitEdge_mem (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length) :
    (cV a l, litV (term ϕ a)[l].1 (!(term ϕ a)[l].2)) ∈ edges ϕ := by
  apply gadgetE_sub ϕ a
  simp only [gadgetE, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨l, List.mem_finRange l, Or.inr (Or.inl rfl)⟩

lemma ccEdge_mem (a : Fin ϕ.terms.length) (l l' : Fin (term ϕ a).length) (h : l < l') :
    (cV a l, cV a l') ∈ edges ϕ := by
  apply gadgetE_sub ϕ a
  simp only [gadgetE, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact Or.inr ⟨l, List.mem_finRange l, Or.inr (Or.inr ⟨l', ⟨List.mem_finRange l', by simpa using h⟩, rfl⟩)⟩

/-- Every edge is one of the five kinds. -/
lemma mem_edges {e : ℕ × ℕ} (he : e ∈ edges ϕ) :
    (∃ v : Fin ϕ.n ⊕ Fin ϕ.m, e = (litV v true, litV v false)) ∨
    (∃ (i : Fin ϕ.n) (b : Bool), e = (primeV i b, litV (Sum.inl i : Fin ϕ.n ⊕ Fin ϕ.m) b)) ∨
    (∃ a : Fin ϕ.terms.length, e = (dV a, hatV)) ∨
    (∃ (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length), e = (cV a l, dV a)) ∨
    (∃ (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length),
        e = (cV a l, litV (term ϕ a)[l].1 (!(term ϕ a)[l].2))) ∨
    (∃ (a : Fin ϕ.terms.length) (l l' : Fin (term ϕ a).length), l < l' ∧ e = (cV a l, cV a l')) := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    true_and] at he
  rcases he with (⟨v, -, rfl⟩ | ⟨i, hi⟩) | ⟨a, ha⟩
  · exact Or.inl ⟨v, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact Or.inr (Or.inl ⟨i, true, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, false, rfl⟩)
  · simp only [gadgetE, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_filter] at ha
    rcases ha with rfl | ⟨l, rfl | rfl | ⟨l', hll', rfl⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, l, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, l, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, l, l', by simpa using hll', rfl⟩))))

lemma loopless : Loopless (edges ϕ) := by
  intro e he
  rcases mem_edges ϕ he with ⟨v, rfl⟩ | ⟨i, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ |
    ⟨a, l, l', h, rfl⟩
  · simp
  · exact (litV_ne_primeV _ _ _ _).symm
  · exact (hat_ne_dV _).symm
  · exact (dV_ne_cV _ _ _).symm
  · exact (litV_ne_cV _ _ _ _).symm
  · simp only [ne_eq, cV_inj, true_and]; exact fun h' => (Fin.ne_of_lt h) (Fin.ext h')

end VHC.VCMA


namespace VHC.VCMA
open BudgetCoreExchange Classical

variable (ϕ : DNF)

abbrev Idx := (Fin ϕ.n ⊕ Fin ϕ.m) ⊕ Fin ϕ.terms.length

def S (W : Finset ℕ) : Finset ℕ := (mainV ϕ).toFinset ∪ W

def primesOf (W : Finset ℕ) : Fin ϕ.n ⊕ Fin ϕ.m → Finset ℕ
  | .inl i => W ∩ {primeV i true, primeV i false}
  | .inr _ => ∅

def blk (W : Finset ℕ) : Idx ϕ → Finset ℕ
  | .inl v => {litV v true, litV v false} ∪ primesOf ϕ W v
  | .inr a => (gadgetV ϕ a).toFinset

def both (W : Finset ℕ) : Fin ϕ.n ⊕ Fin ϕ.m → Prop
  | .inl i => primeV i true ∈ W ∧ primeV i false ∈ W
  | .inr _ => False

noncomputable def μ (W : Finset ℕ) : Idx ϕ → ℕ
  | .inl v => if both ϕ W v then 2 else 1
  | .inr a => (term ϕ a).length

noncomputable def LB (W : Finset ℕ) : ℕ := ∑ i, μ ϕ W i

lemma mem_primesOf {W : Finset ℕ} {v : Fin ϕ.n ⊕ Fin ϕ.m} {x : ℕ} (h : x ∈ primesOf ϕ W v) :
    x ∈ W ∧ ∃ (i : Fin ϕ.n) (b : Bool), v = Sum.inl i ∧ x = primeV i b := by
  cases v with
  | inl i =>
    simp only [primesOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with ⟨hW, h | h⟩
    · exact ⟨hW, i, true, rfl, h⟩
    · exact ⟨hW, i, false, rfl, h⟩
  | inr j => simp [primesOf] at h

lemma hat_not_mem_blk (W : Finset ℕ) (i : Idx ϕ) : hatV ∉ blk ϕ W i := by
  cases i with
  | inl v =>
    simp only [blk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨(litV_ne_hat _ _).symm, (litV_ne_hat _ _).symm⟩, fun h => ?_⟩
    obtain ⟨-, i, b, -, h⟩ := mem_primesOf ϕ h
    exact hat_ne_primeV _ _ h
  | inr a =>
    simp only [blk, List.mem_toFinset, mem_gadget]
    rintro (h | ⟨l, -, h⟩)
    · exact hat_ne_dV _ h
    · exact hat_ne_cV _ _ h

lemma blk_disjoint (W : Finset ℕ) :
    (Set.univ : Set (Idx ϕ)).PairwiseDisjoint (blk ϕ W) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hi hj
  apply hij
  cases i with
  | inl v =>
    cases j with
    | inl v' =>
      simp only [blk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with (rfl | rfl) | hi <;> rcases hj with (h | h) | hj
      all_goals first
        | (simp only [litV_inj] at h; rw [h.1])
        | (obtain ⟨-, i', b', -, h'⟩ := mem_primesOf ϕ hj; exact absurd h' (litV_ne_primeV _ _ _ _))
        | (obtain ⟨-, i', b', -, h'⟩ := mem_primesOf ϕ hi; subst h';
           exact absurd h.symm (litV_ne_primeV _ _ _ _))
        | (obtain ⟨-, i', b', rfl, rfl⟩ := mem_primesOf ϕ hi
           obtain ⟨-, i'', b'', rfl, h'⟩ := mem_primesOf ϕ hj
           simp only [primeV_inj, Fin.val_inj] at h'; rw [h'.1])
    | inr a =>
      exfalso
      simp only [blk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset, mem_gadget] at hi hj
      rcases hj with rfl | ⟨l, -, rfl⟩ <;> rcases hi with (h | h) | hi
      all_goals first
        | exact litV_ne_dV _ _ _ h.symm
        | exact litV_ne_cV _ _ _ _ h.symm
        | (obtain ⟨-, i', b', -, h'⟩ := mem_primesOf ϕ hi
           first | exact dV_ne_primeV _ _ _ h' | exact cV_ne_primeV _ _ _ _ h')
  | inr a =>
    cases j with
    | inl v =>
      exfalso
      simp only [blk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset, mem_gadget] at hi hj
      rcases hi with rfl | ⟨l, -, rfl⟩ <;> rcases hj with (h | h) | hj
      all_goals first
        | exact litV_ne_dV _ _ _ h.symm
        | exact litV_ne_cV _ _ _ _ h.symm
        | (obtain ⟨-, i', b', -, h'⟩ := mem_primesOf ϕ hj
           first | exact dV_ne_primeV _ _ _ h' | exact cV_ne_primeV _ _ _ _ h')
    | inr a' =>
      simp only [blk, List.mem_toFinset, mem_gadget] at hi hj
      rcases hi with rfl | ⟨l, -, rfl⟩ <;> rcases hj with h | ⟨l', -, h⟩
      · rw [dV_inj] at h; rw [Fin.ext h]
      · exact absurd h (dV_ne_cV _ _ _)
      · exact absurd h.symm (dV_ne_cV _ _ _)
      · rw [cV_inj] at h; rw [Fin.ext h.1]

/-- Counting over the disjoint blocks. -/
lemma sum_blk_le (W X : Finset ℕ) :
    ∑ i, (X ∩ blk ϕ W i).card + (if hatV ∈ X then 1 else 0) ≤ X.card := by
  have hd : (Finset.univ : Finset (Idx ϕ)).card = Fintype.card (Idx ϕ) := rfl
  have h1 : (Finset.univ.biUnion fun i => X ∩ blk ϕ W i).card = ∑ i, (X ∩ blk ϕ W i).card := by
    rw [Finset.card_biUnion]
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (blk_disjoint ϕ W (Set.mem_univ i) (Set.mem_univ j) hij))
  have hsub : (Finset.univ.biUnion fun i => X ∩ blk ϕ W i) ∪ (X ∩ {hatV}) ⊆ X := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hx
    rcases hx with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> exact h
  have hdisj : Disjoint (Finset.univ.biUnion fun i => X ∩ blk ϕ W i) (X ∩ {hatV}) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_singleton] at hx hx'
    obtain ⟨i, -, -, hb⟩ := hx
    rw [hx'.2] at hb
    exact hat_not_mem_blk ϕ W i hb
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, h1] at this
  have h2 : (X ∩ {hatV}).card = if hatV ∈ X then 1 else 0 := by
    split_ifs with h
    · rw [Finset.inter_singleton_of_mem h, Finset.card_singleton]
    · rw [Finset.inter_singleton_of_notMem h, Finset.card_empty]
  omega

lemma litT_mem_S (W : Finset ℕ) (v : Fin ϕ.n ⊕ Fin ϕ.m) (b : Bool) : litV v b ∈ S ϕ W :=
  Finset.mem_union_left _ (List.mem_toFinset.2 (litV_mem_mainV ϕ v b))

lemma hat_mem_S (W : Finset ℕ) : hatV ∈ S ϕ W :=
  Finset.mem_union_left _ (List.mem_toFinset.2 (hat_mem_mainV ϕ))

lemma gadget_mem_S (W : Finset ℕ) (a : Fin ϕ.terms.length) {x : ℕ} (hx : x ∈ gadgetV ϕ a) :
    x ∈ S ϕ W :=
  Finset.mem_union_left _ (List.mem_toFinset.2 (gadget_sub_mainV ϕ a hx))

/-- Two distinct gadget vertices are adjacent (in some orientation). -/
lemma gadget_adj (a : Fin ϕ.terms.length) {x y : ℕ} (hx : x ∈ gadgetV ϕ a) (hy : y ∈ gadgetV ϕ a)
    (hxy : x ≠ y) : (x, y) ∈ edges ϕ ∨ (y, x) ∈ edges ϕ := by
  rw [mem_gadget] at hx hy
  rcases hx with rfl | ⟨l, hl, rfl⟩ <;> rcases hy with rfl | ⟨l', hl', rfl⟩
  · exact absurd rfl hxy
  · exact Or.inr (cdEdge_mem ϕ a ⟨l', hl'⟩)
  · exact Or.inl (cdEdge_mem ϕ a ⟨l, hl⟩)
  · rcases lt_or_gt_of_ne (fun h : l = l' => hxy (by rw [h])) with h | h
    · exact Or.inl (ccEdge_mem ϕ a ⟨l, hl⟩ ⟨l', hl'⟩ h)
    · exact Or.inr (ccEdge_mem ϕ a ⟨l', hl'⟩ ⟨l, hl⟩ h)

lemma cover_use {W X : Finset ℕ} (hX : IsVertexCover (S ϕ W) (edges ϕ) X) {x y : ℕ}
    (he : (x, y) ∈ edges ϕ) (hx : x ∈ S ϕ W) (hy : y ∈ S ϕ W) : x ∈ X ∨ y ∈ X :=
  hX.2 _ he hx hy

lemma gadget_lower {W X : Finset ℕ} (hX : IsVertexCover (S ϕ W) (edges ϕ) X)
    (a : Fin ϕ.terms.length) : (term ϕ a).length ≤ (X ∩ (gadgetV ϕ a).toFinset).card := by
  have hle : ((gadgetV ϕ a).toFinset \ X).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hx hy
    rcases gadget_adj ϕ a hx.1 hy.1 hxy with he | he
    · rcases cover_use ϕ hX he (gadget_mem_S ϕ W a hx.1) (gadget_mem_S ϕ W a hy.1) with h | h
      · exact hx.2 h
      · exact hy.2 h
    · rcases cover_use ϕ hX he (gadget_mem_S ϕ W a hy.1) (gadget_mem_S ϕ W a hx.1) with h | h
      · exact hy.2 h
      · exact hx.2 h
  have := Finset.card_sdiff_add_card_inter (gadgetV ϕ a).toFinset X
  rw [gadget_card, Finset.inter_comm] at this
  omega

lemma blk_lower {W X : Finset ℕ} (hX : IsVertexCover (S ϕ W) (edges ϕ) X) (i : Idx ϕ) :
    μ ϕ W i ≤ (X ∩ blk ϕ W i).card := by
  cases i with
  | inr a => exact gadget_lower ϕ hX a
  | inl v =>
    have hlit := cover_use ϕ hX (litEdge_mem ϕ v) (litT_mem_S ϕ W v true) (litT_mem_S ϕ W v false)
    have hT : litV v true ∈ blk ϕ W (.inl v) := by simp [blk]
    have hF : litV v false ∈ blk ϕ W (.inl v) := by simp [blk]
    simp only [μ]
    split_ifs with hb
    · cases v with
      | inr j => exact hb.elim
      | inl i =>
        obtain ⟨hpT, hpF⟩ := hb
        have hpT' : primeV i true ∈ blk ϕ W (.inl (.inl i)) := by simp [blk, primesOf, hpT]
        have hpF' : primeV i false ∈ blk ϕ W (.inl (.inl i)) := by simp [blk, primesOf, hpF]
        have eT := cover_use ϕ hX (primeEdge_mem ϕ i true) (Finset.mem_union_right _ hpT)
          (litT_mem_S ϕ W _ true)
        have eF := cover_use ϕ hX (primeEdge_mem ϕ i false) (Finset.mem_union_right _ hpF)
          (litT_mem_S ϕ W _ false)
        rw [Nat.succ_le_iff, Finset.one_lt_card]
        rcases hlit with h | h
        · rcases eF with h' | h'
          · exact ⟨_, Finset.mem_inter.2 ⟨h, hT⟩, _, Finset.mem_inter.2 ⟨h', hpF'⟩,
              litV_ne_primeV _ _ _ _⟩
          · exact ⟨_, Finset.mem_inter.2 ⟨h, hT⟩, _, Finset.mem_inter.2 ⟨h', hF⟩, by simp⟩
        · rcases eT with h' | h'
          · exact ⟨_, Finset.mem_inter.2 ⟨h, hF⟩, _, Finset.mem_inter.2 ⟨h', hpT'⟩,
              litV_ne_primeV _ _ _ _⟩
          · exact ⟨_, Finset.mem_inter.2 ⟨h, hF⟩, _, Finset.mem_inter.2 ⟨h', hT⟩, by simp⟩
    · rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      rcases hlit with h | h
      · exact ⟨_, Finset.mem_inter.2 ⟨h, hT⟩⟩
      · exact ⟨_, Finset.mem_inter.2 ⟨h, hF⟩⟩

lemma lower_bound {W X : Finset ℕ} (hX : IsVertexCover (S ϕ W) (edges ϕ) X) :
    LB ϕ W + (if hatV ∈ X then 1 else 0) ≤ X.card :=
  le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => blk_lower ϕ hX i) _)
    (sum_blk_le ϕ W X)


/-! ### Constructions of covers -/

lemma mem_S_of_main {W : Finset ℕ} {x : ℕ} (h : x ∈ mainV ϕ) : x ∈ S ϕ W :=
  Finset.mem_union_left _ (List.mem_toFinset.2 h)

lemma prime_mem_W {W : Finset ℕ} {i : ℕ} {b : Bool} (h : primeV i b ∈ S ϕ W) : primeV i b ∈ W := by
  rcases Finset.mem_union.1 h with h | h
  · exact absurd (List.mem_toFinset.1 h) (primeV_not_mem_mainV ϕ i b)
  · exact h

noncomputable def litPart (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) : Finset ℕ :=
  Finset.univ.biUnion fun v =>
    if both ϕ W v then {litV v true, litV v false} else {litV v (val v)}

lemma lit_mem_litPart (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) (v : Fin ϕ.n ⊕ Fin ϕ.m) :
    litV v (val v) ∈ litPart ϕ W val := by
  refine Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, ?_⟩
  split_ifs
  · cases val v <;> simp
  · simp

lemma litBoth_mem (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) {v : Fin ϕ.n ⊕ Fin ϕ.m}
    (h : both ϕ W v) (b : Bool) : litV v b ∈ litPart ϕ W val := by
  refine Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, ?_⟩
  rw [if_pos h]
  cases b <;> simp

lemma litPart_card (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) :
    (litPart ϕ W val).card ≤ ∑ v, μ ϕ W (Sum.inl v) := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
  simp only [μ]
  split_ifs
  · exact Finset.card_le_two
  · simp

lemma litPart_main (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) {x : ℕ}
    (hx : x ∈ litPart ϕ W val) : x ∈ mainV ϕ := by
  obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hx
  split_ifs at hv
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact litV_mem_mainV ϕ _ _
  · rw [Finset.mem_singleton] at hv
    subst hv
    exact litV_mem_mainV ϕ _ _

lemma LB_eq (W : Finset ℕ) :
    LB ϕ W = ∑ v, μ ϕ W (Sum.inl v) + ∑ a, (term ϕ a).length := by
  rw [LB, Fintype.sum_sum_type]
  rfl

/-- All clause vertices of gadget `a`. -/
noncomputable def gadH (a : Fin ϕ.terms.length) : Finset ℕ :=
  (Finset.univ : Finset (Fin (term ϕ a).length)).image fun (l : Fin (term ϕ a).length) => cV a l

/-- `d_a` and the clause vertices of gadget `a` except the skipped one. -/
noncomputable def gadN (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length) (a : Fin ϕ.terms.length) :
    Finset ℕ :=
  insert (dV a) (((Finset.univ : Finset (Fin (term ϕ a).length)).erase (skip a)).image
    fun (l : Fin (term ϕ a).length) => cV a l)

/-- The cover containing `v̂`. -/
noncomputable def YH (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) : Finset ℕ :=
  litPart ϕ W val ∪ Finset.univ.biUnion (gadH ϕ) ∪ {hatV}

/-- The cover avoiding `v̂`, for a falsifying assignment. -/
noncomputable def YN (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool)
    (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length) : Finset ℕ :=
  litPart ϕ W val ∪ Finset.univ.biUnion (gadN ϕ skip)

lemma YH_card (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool) :
    (YH ϕ W val).card ≤ LB ϕ W + 1 := by
  have h1 := litPart_card ϕ W val
  have h2 : (Finset.univ.biUnion (gadH ϕ)).card ≤ ∑ a, (term ϕ a).length :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ =>
      Finset.card_image_le.trans (by simp))
  have h3 := Finset.card_union_le (litPart ϕ W val ∪ Finset.univ.biUnion (gadH ϕ)) {hatV}
  have h4 := Finset.card_union_le (litPart ϕ W val) (Finset.univ.biUnion (gadH ϕ))
  rw [Finset.card_singleton] at h3
  rw [LB_eq]
  unfold YH
  omega

lemma YN_card (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool)
    (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length) :
    (YN ϕ W val skip).card ≤ LB ϕ W := by
  have h1 := litPart_card ϕ W val
  have h2 : (Finset.univ.biUnion (gadN ϕ skip)).card ≤ ∑ a, (term ϕ a).length := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
    have hpos := (skip a).2
    have := Finset.card_insert_le (dV a) (((Finset.univ : Finset (Fin (term ϕ a).length)).erase
      (skip a)).image fun (l : Fin (term ϕ a).length) => cV a l)
    have h' := Finset.card_image_le (s := (Finset.univ : Finset (Fin (term ϕ a).length)).erase
      (skip a)) (f := fun (l : Fin (term ϕ a).length) => cV a l)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h'
    unfold gadN
    omega
  have h4 := Finset.card_union_le (litPart ϕ W val) (Finset.univ.biUnion (gadN ϕ skip))
  rw [LB_eq]
  unfold YN
  omega

lemma cV_mem_gadH (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length) :
    cV a l ∈ Finset.univ.biUnion (gadH ϕ) :=
  Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩

lemma cV_mem_gadN (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length)
    (a : Fin ϕ.terms.length) (l : Fin (term ϕ a).length) (h : l ≠ skip a) :
    cV a l ∈ Finset.univ.biUnion (gadN ϕ skip) :=
  Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨l, Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, rfl⟩)⟩

lemma dV_mem_gadN (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length)
    (a : Fin ϕ.terms.length) : dV a ∈ Finset.univ.biUnion (gadN ϕ skip) :=
  Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_insert_self _ _⟩

lemma YH_cover (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool)
    (hcons : ∀ (i : Fin ϕ.n) (b : Bool), primeV i b ∈ W → ¬ both ϕ W (.inl i) →
      val (.inl i) = b) :
    IsVertexCover (S ϕ W) (edges ϕ) (YH ϕ W val) := by
  have hL : ∀ x, x ∈ litPart ϕ W val → x ∈ YH ϕ W val := fun x h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hG : ∀ x, x ∈ Finset.univ.biUnion (gadH ϕ) → x ∈ YH ϕ W val := fun x h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hH : hatV ∈ YH ϕ W val := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  refine ⟨fun x hx => ?_, fun e he h1 h2 => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact mem_S_of_main ϕ (litPart_main ϕ W val hx)
      · obtain ⟨a, -, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
        exact mem_S_of_main ϕ (gadget_sub_mainV ϕ a (cV_mem_gadget ϕ a l.2))
    · rw [Finset.mem_singleton.1 hx]
      exact hat_mem_S ϕ W
  rcases mem_edges ϕ he with ⟨v, rfl⟩ | ⟨i, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ |
    ⟨a, l, l', -, rfl⟩
  · have := lit_mem_litPart ϕ W val v
    cases h : val v
    · rw [h] at this; exact Or.inr (hL _ this)
    · rw [h] at this; exact Or.inl (hL _ this)
  · have hW := prime_mem_W ϕ h1
    refine Or.inr (hL _ ?_)
    by_cases hb : both ϕ W (.inl i)
    · exact litBoth_mem ϕ W val hb b
    · have := lit_mem_litPart ϕ W val (.inl i)
      rwa [hcons i b hW hb] at this
  · exact Or.inr hH
  · exact Or.inl (hG _ (cV_mem_gadH ϕ a l))
  · exact Or.inl (hG _ (cV_mem_gadH ϕ a l))
  · exact Or.inl (hG _ (cV_mem_gadH ϕ a l))

lemma YN_cover (W : Finset ℕ) (val : Fin ϕ.n ⊕ Fin ϕ.m → Bool)
    (hcons : ∀ (i : Fin ϕ.n) (b : Bool), primeV i b ∈ W → ¬ both ϕ W (.inl i) →
      val (.inl i) = b)
    (skip : ∀ a : Fin ϕ.terms.length, Fin (term ϕ a).length)
    (hskip : ∀ a, val (term ϕ a)[skip a].1 = !(term ϕ a)[skip a].2) :
    IsVertexCover (S ϕ W) (edges ϕ) (YN ϕ W val skip) := by
  have hL : ∀ x, x ∈ litPart ϕ W val → x ∈ YN ϕ W val skip := fun x h =>
    Finset.mem_union_left _ h
  have hG : ∀ x, x ∈ Finset.univ.biUnion (gadN ϕ skip) → x ∈ YN ϕ W val skip := fun x h =>
    Finset.mem_union_right _ h
  refine ⟨fun x hx => ?_, fun e he h1 h2 => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact mem_S_of_main ϕ (litPart_main ϕ W val hx)
    · obtain ⟨a, -, hx⟩ := Finset.mem_biUnion.1 hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mem_S_of_main ϕ (gadget_sub_mainV ϕ a (dV_mem_gadget ϕ a))
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
        exact mem_S_of_main ϕ (gadget_sub_mainV ϕ a (cV_mem_gadget ϕ a l.2))
  rcases mem_edges ϕ he with ⟨v, rfl⟩ | ⟨i, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ |
    ⟨a, l, l', hll, rfl⟩
  · have := lit_mem_litPart ϕ W val v
    cases h : val v
    · rw [h] at this; exact Or.inr (hL _ this)
    · rw [h] at this; exact Or.inl (hL _ this)
  · have hW := prime_mem_W ϕ h1
    refine Or.inr (hL _ ?_)
    by_cases hb : both ϕ W (.inl i)
    · exact litBoth_mem ϕ W val hb b
    · have := lit_mem_litPart ϕ W val (.inl i)
      rwa [hcons i b hW hb] at this
  · exact Or.inl (hG _ (dV_mem_gadN ϕ skip a))
  · exact Or.inr (hG _ (dV_mem_gadN ϕ skip a))
  · by_cases hs : l = skip a
    · subst hs
      have := lit_mem_litPart ϕ W val (term ϕ a)[skip a].1
      rw [hskip a] at this
      exact Or.inr (hL _ this)
    · exact Or.inl (hG _ (cV_mem_gadN ϕ skip a l hs))
  · by_cases hs : l = skip a
    · subst hs
      exact Or.inr (hG _ (cV_mem_gadN ϕ skip a l' (ne_of_gt hll)))
    · exact Or.inl (hG _ (cV_mem_gadN ϕ skip a l hs))

/-! ### Tight covers -/

lemma tight {W Y : Finset ℕ} (hY : IsVertexCover (S ϕ W) (edges ϕ) Y) (hc : Y.card ≤ LB ϕ W) :
    hatV ∉ Y ∧ ∀ i, (Y ∩ blk ϕ W i).card = μ ϕ W i := by
  have h1 := lower_bound ϕ hY
  have h2 := sum_blk_le ϕ W Y
  have hle : ∀ i ∈ (Finset.univ : Finset (Idx ϕ)), μ ϕ W i ≤ (Y ∩ blk ϕ W i).card :=
    fun i _ => blk_lower ϕ hY i
  have hs := Finset.sum_le_sum hle
  have hLB : LB ϕ W = ∑ i, μ ϕ W i := rfl
  refine ⟨fun hh => by rw [if_pos hh] at h1; omega, ?_⟩
  have heq : ∑ i, μ ϕ W i = ∑ i, (Y ∩ blk ϕ W i).card := by
    split_ifs at h2 <;> omega
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 heq i (Finset.mem_univ _)).symm

/-! ### Formula evaluation -/

lemma litTrue_iff {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (ℓ : Lit n m) :
    DNF.litTrue x y ℓ = true ↔ Sum.elim x y ℓ.1 = ℓ.2 := by
  obtain ⟨v, b⟩ := ℓ
  cases v <;> simp [DNF.litTrue]

lemma exists_false_lit (x : Fin ϕ.n → Bool) (y : Fin ϕ.m → Bool) (h : ¬ ϕ.Eval x y)
    (a : Fin ϕ.terms.length) :
    ∃ l : Fin (term ϕ a).length, Sum.elim x y (term ϕ a)[l].1 = !(term ϕ a)[l].2 := by
  by_contra hc
  push Not at hc
  apply h
  refine ⟨term ϕ a, by simp [term], fun ℓ hℓ => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hℓ
  rw [litTrue_iff]
  have key : ∀ c b : Bool, c ≠ !b → c = b := by decide
  exact key _ _ (hc ⟨l, hl⟩)

lemma not_eval_of (x : Fin ϕ.n → Bool) (y : Fin ϕ.m → Bool)
    (h : ∀ a : Fin ϕ.terms.length, ∃ l : Fin (term ϕ a).length,
      Sum.elim x y (term ϕ a)[l].1 = !(term ϕ a)[l].2) : ¬ ϕ.Eval x y := by
  rintro ⟨t, ht, hall⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨l, hl⟩ := h ⟨i, hi⟩
  have := (litTrue_iff x y _).1 (hall _ (List.getElem_mem (l := ϕ.terms[i]) l.2))
  have key : ∀ c b : Bool, c = !b → c = b → False := by decide
  exact key _ _ hl this

/-! ### The two directions -/

def Wα (α : Fin ϕ.n → Bool) : Finset ℕ := Finset.univ.image fun i : Fin ϕ.n => primeV i (α i)

lemma mem_Wα {α : Fin ϕ.n → Bool} {i : Fin ϕ.n} {b : Bool} :
    primeV i b ∈ Wα ϕ α ↔ b = α i := by
  simp only [Wα, Finset.mem_image, Finset.mem_univ, true_and, primeV_inj, Fin.val_inj]
  constructor
  · rintro ⟨j, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨i, rfl, rfl⟩

lemma Wα_sub (α : Fin ϕ.n → Bool) : Wα ϕ α ⊆ (primes ϕ).toFinset := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact List.mem_toFinset.2 (primeV_mem_primes ϕ i _)

lemma Wα_card (α : Fin ϕ.n → Bool) : (Wα ϕ α).card ≤ ϕ.n :=
  Finset.card_image_le.trans (by simp)

lemma extract (α : Fin ϕ.n → Bool) (hα : ∀ y, ϕ.Eval α y) {Y : Finset ℕ}
    (hY : IsVertexCover (S ϕ (Wα ϕ α)) (edges ϕ) Y) (hc : Y.card ≤ LB ϕ (Wα ϕ α)) : False := by
  obtain ⟨hhat, hblk⟩ := tight ϕ hY hc
  set W := Wα ϕ α with hWdef
  have hnb : ∀ v, ¬ both ϕ W v := by
    rintro (i | j) h
    · obtain ⟨hT, hF⟩ := h
      have e1 := (mem_Wα ϕ).1 hT
      have e2 := (mem_Wα ϕ).1 hF
      rw [← e1] at e2
      exact Bool.false_ne_true e2
    · exact h
  have h1 : ∀ v, (Y ∩ blk ϕ W (.inl v)).card = 1 := fun v => by
    rw [hblk]; simp [μ, hnb v]
  have huniq : ∀ v x y, x ∈ Y → x ∈ blk ϕ W (.inl v) → y ∈ Y → y ∈ blk ϕ W (.inl v) → x = y :=
    fun v x y hx hx' hy hy' => Finset.card_le_one.1 (h1 v).le x (Finset.mem_inter.2 ⟨hx, hx'⟩) y
      (Finset.mem_inter.2 ⟨hy, hy'⟩)
  have hlitblk : ∀ v b, litV v b ∈ blk ϕ W (.inl v) := by
    intro v b; cases b <;> simp [blk]
  have hone : ∀ v b, litV v b ∈ Y → litV v (!b) ∉ Y := fun v b h h' => by
    have := huniq v _ _ h (hlitblk v b) h' (hlitblk v (!b))
    cases b <;> simp at this
  have hsome : ∀ v, litV v true ∈ Y ∨ litV v false ∈ Y := fun v =>
    hY.2 _ (litEdge_mem ϕ v) (litT_mem_S ϕ W v true) (litT_mem_S ϕ W v false)
  have hx : ∀ i : Fin ϕ.n, litV (Sum.inl i : Fin ϕ.n ⊕ Fin ϕ.m) (α i) ∈ Y := by
    intro i
    have hp : primeV i (α i) ∈ W := (mem_Wα ϕ).2 rfl
    rcases hY.2 _ (primeEdge_mem ϕ i (α i)) (Finset.mem_union_right _ hp)
      (litT_mem_S ϕ W _ _) with h | h
    · exfalso
      have hpb : primeV i (α i) ∈ blk ϕ W (.inl (.inl i)) := by
        simp only [blk, primesOf, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        refine Or.inr ⟨hp, ?_⟩
        cases α i <;> simp
      rcases hsome (.inl i) with h' | h'
      · exact litV_ne_primeV _ _ _ _ (huniq _ _ _ h' (hlitblk _ _) h hpb)
      · exact litV_ne_primeV _ _ _ _ (huniq _ _ _ h' (hlitblk _ _) h hpb)
    · exact h
  let β : Fin ϕ.m → Bool := fun j => decide (litV (Sum.inr j : Fin ϕ.n ⊕ Fin ϕ.m) true ∈ Y)
  have hval : ∀ v b, litV v b ∈ Y → b = Sum.elim α β v := by
    intro v b h
    cases v with
    | inl i =>
      by_contra hne
      have key : ∀ b c : Bool, b ≠ c → c = !b := by decide
      have e := key b (α i) hne
      have := hx i
      rw [e] at this
      exact hone _ _ h this
    | inr j =>
      cases b
      · have := hone _ _ h
        simp only [Bool.not_false] at this
        simp [β, this]
      · simp [β, h]
  apply not_eval_of ϕ α β _ (hα β)
  intro a
  have hd : (dV a : ℕ) ∈ Y := (hY.2 _ (dhatEdge_mem ϕ a)
    (gadget_mem_S ϕ W a (dV_mem_gadget ϕ a)) (hat_mem_S ϕ W)).resolve_right hhat
  have hga : (Y ∩ (gadgetV ϕ a).toFinset).card = (term ϕ a).length := hblk (.inr a)
  have hns : ¬ (gadgetV ϕ a).toFinset ⊆ Y := fun hs => by
    rw [Finset.inter_eq_right.2 hs, gadget_card] at hga; omega
  rw [Finset.not_subset] at hns
  obtain ⟨x, hx', hxY⟩ := hns
  rw [List.mem_toFinset, mem_gadget] at hx'
  rcases hx' with rfl | ⟨l, hl, rfl⟩
  · exact absurd hd hxY
  · refine ⟨⟨l, hl⟩, ?_⟩
    have := (hY.2 _ (clitEdge_mem ϕ a ⟨l, hl⟩) (gadget_mem_S ϕ W a (cV_mem_gadget ϕ a hl))
      (litT_mem_S ϕ W _ _)).resolve_left hxY
    exact (hval _ _ this).symm

/-- `α i` is `false` exactly when only the negative copy of `xᵢ` was added. -/
def alphaOf (W : Finset ℕ) (i : Fin ϕ.n) : Bool :=
  !decide (primeV i false ∈ W ∧ primeV i true ∉ W)

/-- **Correctness of the gadget**: `∃x∀y ϕ` iff the built instance is a yes-instance of
Vertex-Cover-Member-Add. -/
theorem correct_aux : ϕ.QTrue ↔ VCMemberAdd (inst ϕ) := by
  show _ ↔ Loopless (edges ϕ) ∧ hatV ∈ mainV ϕ ∧ ∃ W : Finset ℕ, W ⊆ (primes ϕ).toFinset ∧
    W.card ≤ ϕ.n ∧ InMinVertexCover ((mainV ϕ).toFinset ∪ W) (edges ϕ) hatV
  constructor
  · rintro ⟨α, hα⟩
    let val : Fin ϕ.n ⊕ Fin ϕ.m → Bool := Sum.elim α (fun _ => false)
    have hcons : ∀ (i : Fin ϕ.n) (b : Bool), primeV i b ∈ Wα ϕ α →
        ¬ both ϕ (Wα ϕ α) (.inl i) → val (.inl i) = b :=
      fun i b h _ => ((mem_Wα ϕ).1 h).symm
    refine ⟨loopless ϕ, hat_mem_mainV ϕ, Wα ϕ α, Wα_sub ϕ α, Wα_card ϕ α, YH ϕ (Wα ϕ α) val,
      YH_cover ϕ _ val hcons, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
    intro Y hY
    by_contra hlt
    push Not at hlt
    have := YH_card ϕ (Wα ϕ α) val
    exact extract ϕ α hα hY (by omega)
  · rintro ⟨-, -, W, -, -, X, hX, hhatX, hmin⟩
    refine ⟨alphaOf ϕ W, fun β => ?_⟩
    by_contra hne
    choose skip hskip using exists_false_lit ϕ _ _ hne
    have hcons : ∀ (i : Fin ϕ.n) (b : Bool), primeV i b ∈ W → ¬ both ϕ W (.inl i) →
        Sum.elim (alphaOf ϕ W) β (.inl i) = b := by
      intro i b hb hnb
      simp only [both] at hnb
      cases b
      · have : primeV i true ∉ W := fun h => hnb ⟨h, hb⟩
        simp [alphaOf, hb, this]
      · simp [alphaOf, hb]
    have hYc := YN_card ϕ W (Sum.elim (alphaOf ϕ W) β) skip
    have h1 := hmin _ (YN_cover ϕ W _ hcons skip hskip)
    have h2 := lower_bound ϕ hX
    rw [if_pos hhatX] at h2
    omega

end VHC.VCMA

theorem solution (ϕ : BudgetCoreExchange.DNF) :
    ϕ.QTrue ↔ VHC.VCMemberAdd (VHC.VCMA.inst ϕ) :=
  VHC.VCMA.correct_aux ϕ
