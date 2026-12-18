-- Prove2me | solution 1 for Prove2MeOrientedTreeGP.minimum_chain_partition
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:31:25.868287+00:00
-- url     : https://prove2.me/submissions/43528d71-8abd-42a4-aaae-d1cc77d84996

import Definitions.hex_17.hex_18.Def_Prove2MeOrientedTreeGP

open Prove2MeOrientedTreeGP Finset Relation
open scoped BigOperators Classical

namespace OrientedChainProof

variable {V : Type*} {E : V → V → Prop} {x y z : V}

private lemma walk_split {n : ℕ} : Walk E x z (n + 1) ↔ ∃ y, E x y ∧ Walk E y z n := by
  constructor
  · rintro ⟨p, rfl, rfl, hp⟩
    refine ⟨p (Fin.succ 0), hp 0, fun i => p i.succ, rfl, rfl, fun i => ?_⟩
    exact hp i.succ
  · rintro ⟨y, hxy, p, rfl, rfl, hp⟩
    refine ⟨Fin.cons x p, Fin.cons_zero .., ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hxy
      | succ i =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hp i

private lemma walk_zero : Walk E x y 0 ↔ x = y := by
  constructor
  · rintro ⟨p, rfl, rfl, _⟩
    rfl
  · rintro rfl
    exact ⟨fun _ => x, rfl, rfl, Fin.elim0⟩

private lemma walk_append {m n : ℕ} (h : Walk E x y m) (k : Walk E y z n) :
    Walk E x z (m + n) := by
  induction m generalizing x with
  | zero => rw [zero_add, walk_zero.mp h]; exact k
  | succ m ih =>
    obtain ⟨u, hx, hu⟩ := walk_split.mp h
    rw [Nat.succ_add]
    exact walk_split.mpr ⟨u, hx, ih hu⟩

private lemma reach_trans (h : Reach E x y) (k : Reach E y z) : Reach E x z :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  ⟨_, walk_append h k⟩

variable [Fintype V]

-- Each arc cuts the tree into two parts. Count the cuts on whose head side a vertex lies.
private lemma tree_height (G : SimpleGraph V) (hG : G.IsTree) (hE : Orientation G E) :
    ∃ d : V → ℕ, ∀ u v, E u v → d v = d u + 1 := by
  let A := univ.filter fun e : V × V => E e.1 e.2
  let side (e : V × V) (v : V) := (G.deleteEdges {s(e.1, e.2)}).Reachable e.2 v
  let f (v : V) (e : V × V) : ℕ := if side e v then 1 else 0
  refine ⟨fun v => ∑ e ∈ A, f v e, ?_⟩
  intro u v huv
  have hadj := (hE u v).1.mpr (.inl huv)
  have hb := SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj)
  have hu : ¬ side (u, v) u := fun h => hb h.symm
  have hv : side (u, v) v := .rfl
  have hA : (u, v) ∈ A := mem_filter.mpr ⟨mem_univ _, huv⟩
  change (∑ e ∈ A, f v e) = (∑ e ∈ A, f u e) + 1
  rw [← add_sum_erase A (f v) hA, ← add_sum_erase A (f u) hA]
  have heq : ∑ e ∈ A.erase (u, v), f v e = ∑ e ∈ A.erase (u, v), f u e := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ he
    obtain ⟨hne, he⟩ := mem_erase.mp he
    have hab : E a b := (mem_filter.mp he).2
    have h : (G.deleteEdges {s(a,b)}).Adj u v := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hne rfl
      · exact (hE _ _).2 ⟨huv, hab⟩
    have hside : side (a,b) v ↔ side (a,b) u :=
      ⟨fun p => p.trans h.symm.reachable, fun p => p.trans h.reachable⟩
    simp only [f, hside]
  rw [heq, show f v (u,v) = 1 from if_pos hv, show f u (u,v) = 0 from if_neg hu]
  omega

omit [Fintype V] in
private lemma walk_height {d : V → ℕ} (hd : ∀ u v, E u v → d v = d u + 1)
    {n : ℕ} (h : Walk E x y n) : d y = d x + n := by
  induction n generalizing x with
  | zero => rw [walk_zero.mp h, add_zero]
  | succ n ih =>
    obtain ⟨u, hx, hu⟩ := walk_split.mp h
    rw [ih hu, hd _ _ hx]
    omega

private lemma upper {d : V → ℕ} (hd : ∀ u v, E u v → d v = d u + 1)
    (P : Finset (Finset V)) (hP : ChainPartition E P) : gp E ≤ ∑ B ∈ P, min 2 B.card := by
  apply csSup_le
  · exact ⟨0, ∅, by simp [IsGP], rfl⟩
  rintro _ ⟨S, hS, rfl⟩
  have hn : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      Reach E a b → Reach E b c → False := by
    rintro a ha b hb c hc h1 h2 h3 ⟨m, hm⟩ ⟨n, hn⟩
    refine hS a ha b hb c hc h1 h2 h3 ⟨m, n, hm, hn, fun l hl => ?_⟩
    have := walk_height hd (walk_append hm hn)
    have := walk_height hd hl
    omega
  calc
    S.card ≤ (P.biUnion fun B => S ∩ B).card := by
      apply card_le_card
      intro u hu
      obtain ⟨B, ⟨hB, hub⟩, _⟩ := hP.1 u
      exact mem_biUnion.mpr ⟨B, hB, mem_inter.mpr ⟨hu, hub⟩⟩
    _ ≤ ∑ B ∈ P, (S ∩ B).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro B hB
      refine le_min ?_ (card_le_card inter_subset_right)
      by_contra! h
      obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
      obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      obtain ⟨hb,hb'⟩ := mem_inter.mp hb
      obtain ⟨hc,hc'⟩ := mem_inter.mp hc
      have cmp := (hP.2 B hB).2
      rcases cmp a ha' b hb' with h | h
      · rcases cmp b hb' c hc' with k | k
        · exact hn a ha b hb c hc hab hac hbc h k
        rcases cmp a ha' c hc' with l | l
        · exact hn a ha c hc b hb hac hab hbc.symm l k
        · exact hn c hc a ha b hb hac.symm hbc.symm hab l h
      · rcases cmp a ha' c hc' with k | k
        · exact hn b hb a ha c hc hab.symm hbc hac h k
        rcases cmp b hb' c hc' with l | l
        · exact hn b hb c hc a ha hbc hab.symm hac.symm l k
        · exact hn c hc b hb a ha hbc.symm hac.symm hab.symm l h

-- Integral assignment duality: at a minimum, the tight pairs satisfy Hall's condition.
private lemma assignment (w : V → V → ℤ) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 2) :
    ∃ (l r : V → ℤ) (σ : Equiv.Perm V),
      (∀ i j, w i j ≤ l i + r j) ∧ ∀ i, w i (σ i) = l i + r (σ i) := by
  let feasible (l r : V → ℤ) := ∀ i j, w i j ≤ l i + r j
  let objective (n : ℤ) := ∃ l r, feasible l r ∧ (∑ i, l i) + (∑ j, r j) = n
  have low : ∃ b, ∀ n, objective n → b ≤ n := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l,r,h,rfl⟩
    rw [← sum_add_distrib]
    exact sum_nonneg fun i _ => (hw i i).1.trans (h i i)
  have init : ∃ n, objective n := by
    refine ⟨_, fun _ => 2, fun _ => 0, ?_, rfl⟩
    intro i j
    exact (hw i j).2.trans_eq (add_zero _).symm
  obtain ⟨_, ⟨l,r,h,rfl⟩, hmin⟩ := Int.exists_least_of_bdd low init
  let t (i : V) := univ.filter fun j => w i j = l i + r j
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    let u := s.biUnion t
    let L i := l i - if i ∈ s then 1 else 0
    let R j := r j + if j ∈ u then 1 else 0
    have good : feasible L R := by
      intro i j
      have hij := h i j
      have ht : i ∈ s → w i j = l i + r j → j ∈ u := fun hi he =>
        mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      dsimp [L, R]
      split_ifs with hi hj
      · omega
      · have hne : w i j ≠ l i + r j := fun he => hj (ht hi he)
        omega
      · omega
      · omega
    have hh := hmin _ ⟨L, R, good, rfl⟩
    have count (a : Finset V) : (∑ i, if i ∈ a then (1 : ℤ) else 0) = a.card := by
      simp
    dsimp [L, R] at hh
    rw [sum_sub_distrib, sum_add_distrib, count, count] at hh
    change s.card ≤ u.card
    omega
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨l,r, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    h, fun i => (mem_filter.mp (ht i)).2⟩

omit [Fintype V] in
private lemma comparable {R : V → V → Prop} (det : ∀ a b c, R a b → R a c → b = c)
    (h : ReflTransGen R x y) (k : ReflTransGen R x z) :
    ReflTransGen R y z ∨ ReflTransGen R z y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .inl k
  | @head a b hab h ih =>
    rcases k.cases_head with rfl | ⟨c,hac,k⟩
    · exact .inr (h.head hab)
    obtain rfl := det _ _ _ hab hac
    exact ih k

private noncomputable def weight (E : V → V → Prop) (i j : V) : ℤ :=
  if i = j then 1 else if Reach E i j then 2 else 0

-- Retain only the strict forward pairs of a permutation. Their terminal fibers are chains.
private lemma perm_partition {d : V → ℕ} (hd : ∀ u v, E u v → d v = d u + 1)
    (σ : Equiv.Perm V) : ∃ P : Finset (Finset V), ChainPartition E P ∧
      (↑(∑ B ∈ P, min 2 B.card) : ℤ) ≤ ∑ i, (2 - weight E i (σ i)) := by
  let R (a b : V) := σ a = b ∧ a ≠ b ∧ Reach E a b
  let T := univ.filter fun a => ¬ R a (σ a)
  let block (a : V) := univ.filter fun b => ReflTransGen R b a
  have mem (a b : V) : b ∈ block a ↔ ReflTransGen R b a := by simp [block]
  have stop (a : V) (ha : a ∈ T) (b : V) (h : ReflTransGen R a b) : a = b := by
    rcases h.cases_head with e | ⟨c,k,_⟩
    · exact e
    · exact False.elim ((mem_filter.mp ha).2 (k.1.symm ▸ k : R a (σ a)))
  have uniq (a b : V) (ha : a ∈ T) (hb : b ∈ T) (v : V)
      (h : v ∈ block a) (k : v ∈ block b) : a = b := by
    rcases comparable (R := R) (fun _ _ _ p q => p.1.symm.trans q.1)
        ((mem _ _).mp h) ((mem _ _).mp k) with e | e
    · exact stop _ ha _ e
    · exact (stop _ hb _ e).symm
  have cover (v : V) : ∃ a ∈ T, v ∈ block a := by
    let U := univ.filter fun a => ReflTransGen R v a
    obtain ⟨a,ha,hm⟩ := U.exists_max_image d ⟨v, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩
    have hv := (mem_filter.mp ha).2
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem _ _).mpr hv⟩
    intro h
    have hle := hm (σ a) (mem_filter.mpr ⟨mem_univ _, hv.tail h⟩)
    obtain ⟨n,hn⟩ := h.2.2
    have hlen := walk_height hd hn
    have hz : n = 0 := by omega
    subst n
    exact h.2.1 (walk_zero.mp hn)
  have incl {a b : V} (h : ReflTransGen R a b) : Reach E a b := by
    induction h with
    | refl => exact ⟨0, walk_zero.mpr rfl⟩
    | tail _ k ih => exact reach_trans ih k.2.2
  refine ⟨T.image block, ⟨?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨a,ha,h⟩ := cover v
    refine ⟨block a, ⟨mem_image_of_mem _ ha, h⟩, ?_⟩
    rintro B ⟨hB,k⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact congrArg block (uniq _ _ hb ha v k h)
  · intro B hB
    obtain ⟨a,_,rfl⟩ := mem_image.mp hB
    refine ⟨⟨a, (mem _ _).mpr .refl⟩, ?_⟩
    intro u hu v hv
    have det : ∀ i j k, Function.swap R i j → Function.swap R i k → j = k :=
      fun _ _ _ p q => σ.injective (p.1.trans q.1.symm)
    rcases comparable det (reflTransGen_swap.mpr ((mem _ _).mp hu))
        (reflTransGen_swap.mpr ((mem _ _).mp hv)) with e | e
    · exact .inr (incl (reflTransGen_swap.mp e))
    · exact .inl (incl (reflTransGen_swap.mp e))
  · have inj : Set.InjOn block (T : Set V) := by
      intro a ha b hb he
      have ha' : a ∈ block a := (mem _ _).mpr .refl
      exact uniq _ _ ha hb a ha' (he ▸ ha')
    rw [sum_image inj, Nat.cast_sum]
    have hsum : (∑ i ∈ T, (2 - weight E i (σ i))) = ∑ i, (2 - weight E i (σ i)) := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h : R i (σ i) := by simpa [T] using hi
      simp [weight, h.2.1, h.2.2]
    rw [← hsum]
    apply sum_le_sum
    intro i hi
    by_cases hfix : i = σ i
    · have hsub : block i ⊆ {i} := by
        intro j hj
        rcases ((mem _ _).mp hj).cases_tail with e | ⟨k,_,h⟩
        · exact mem_singleton.mpr e.symm
        · exact False.elim (h.2.1 (σ.injective (h.1.trans hfix)))
      have hc := card_le_card hsub
      rw [card_singleton] at hc
      rw [weight, if_pos hfix]
      omega
    · have hn : ¬ Reach E i (σ i) := fun h => (mem_filter.mp hi).2 ⟨rfl,hfix,h⟩
      rw [weight, if_neg hfix, if_neg hn]
      omega

private lemma attain {d : V → ℕ} (hd : ∀ u v, E u v → d v = d u + 1) :
    ∃ P : Finset (Finset V), ChainPartition E P ∧ (∑ B ∈ P, min 2 B.card) ≤ gp E := by
  have bounds (i j : V) : 0 ≤ weight E i j ∧ weight E i j ≤ 2 := by
    unfold weight
    split_ifs <;> decide
  obtain ⟨l,r,σ,h,hσ⟩ := assignment (weight E) bounds
  let S := univ.filter fun i => l i + r i = 1
  have hS : IsGP E S := by
    rintro x hx y hy z hz hxy _ hyz ⟨m,n,hm,hn,_⟩
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    have h3 := (mem_filter.mp hz).2
    have h4 := h x y
    have h5 := h y z
    have h6 := (bounds z x).1.trans (h z x)
    rw [weight, if_neg hxy, if_pos (show Reach E x y from ⟨m,hm⟩)] at h4
    rw [weight, if_neg hyz, if_pos (show Reach E y z from ⟨n,hn⟩)] at h5
    omega
  have hcard : S.card ≤ gp E := by
    apply le_csSup _ (show S.card ∈ {n | ∃ A : Finset V, IsGP E A ∧ n = A.card} from ⟨S,hS,rfl⟩)
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨A,_,rfl⟩
    exact card_le_univ A
  obtain ⟨P,hP,hcost⟩ := perm_partition hd σ
  refine ⟨P,hP,le_trans ?_ hcard⟩
  have eqsum : (∑ i, (2 - weight E i (σ i))) = ∑ i, (2 - (l i + r i)) := by
    simp_rw [hσ, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp σ r]
  have hle : (∑ i, (2 - (l i + r i))) ≤ (S.card : ℤ) := by
    calc
      _ ≤ ∑ i, if l i + r i = 1 then (1 : ℤ) else 0 := by
        apply sum_le_sum
        intro i _
        have hii := h i i
        rw [weight, if_pos rfl] at hii
        split <;> omega
      _ = _ := by simp [S]
  exact_mod_cast hcost.trans (eqsum.le.trans hle)

end OrientedChainProof

open OrientedChainProof

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) :
    IsLeast {c | ∃ P : Finset (Finset V), ChainPartition E P ∧ c=∑ B ∈ P, min 2 B.card} (gp E) := by
  obtain ⟨_,hd⟩ := tree_height G hG hE
  obtain ⟨P,hP,h⟩ := attain hd
  refine ⟨⟨P,hP,le_antisymm (upper hd P hP) h⟩, ?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact upper hd Q hQ
