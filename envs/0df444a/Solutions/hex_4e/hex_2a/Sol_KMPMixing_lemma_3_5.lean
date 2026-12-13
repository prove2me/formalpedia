-- Prove2me | solution 1 for KMPMixing.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-12T23:09:04.438243+00:00
-- url     : https://prove2.me/submissions/60ce57cc-9a0a-4971-82a3-2b30b1be9dc6

import Definitions.hex_ea.hex_4e.Def_KMPMixing_labeledChain
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Powerset

open MarkovMixing

open KMPMixing

variable {d t : ℕ}

/- A multiplicity vector is a multiset of t vertices. -/
private theorem state_card (hd : 2 ≤ d) (t : ℕ) :
    Fintype.card (State d t) = (t + d - 1).choose (d - 1) := by
  let e : State d t ≃ Sym (Fin d) t :=
    (Equiv.subtypeEquivRight fun _ => Finset.Nat.mem_antidiagonalTuple).trans
      (Sym.equivNatSumOfFintype (Fin d) t).symm
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm d t]
  exact Nat.choose_symm_of_eq_add (by omega)

/- Assign the t labels bijectively to the slots specified by r. -/
private theorem realize_counts (r : State d t) :
    ∃ x : Fin t → Fin d, unlabel x = r := by
  let e : Fin t ≃ (Σ i : Fin d, Fin (r.val i)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      exact (Finset.Nat.mem_antidiagonalTuple.mp r.property).symm)
  refine ⟨fun ℓ => (e ℓ).1, Subtype.ext ?_⟩
  funext i
  change count (fun ℓ => (e ℓ).1) i = r.val i
  rw [count, Finset.card_filter]
  calc
    _ = ∑ p : (Σ v : Fin d, Fin (r.val v)), if p.1 = i then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = r.val i := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro j _ hji
        simp only [if_neg hji, Finset.sum_const_zero]

private theorem count_eq_of_unlabel_eq {x : Fin t → Fin d} {r : State d t}
    (h : unlabel x = r) (i : Fin d) : count x i = r.val i :=
  congrArg (fun s : State d t => s.val i) h

/- If x and y have the same counts, the relabelings taking x to y form a
   translate of the permutations that preserve x. -/
private theorem relabeling_card (x y : Fin t → Fin d) (h : unlabel x = unlabel y) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x ∘ σ = y).card =
      ∏ i, (count x i).factorial := by
  classical
  let e (i : Fin d) : {ℓ // y ℓ = i} ≃ {ℓ // x ℓ = i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (count_eq_of_unlabel_eq h i).symm)
  let τ : Equiv.Perm (Fin t) := Equiv.ofFiberEquiv e
  have hτ : x ∘ τ = y := funext (Equiv.ofFiberEquiv_map e)
  calc
    _ = (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x ∘ σ = x).card := by
      symm
      apply Finset.card_equiv (Equiv.mulRight τ)
      intro σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hτ]
      change x ∘ σ = x ↔ (x ∘ σ) ∘ τ = x ∘ τ
      exact τ.surjective.right_cancellable.symm
    _ = _ := by
      simpa only [Fintype.card_subtype, count] using DomMulAct.stabilizer_card x

private theorem label_fiber_card (r : State d t) :
    (Finset.univ.filter fun y : Fin t → Fin d => unlabel y = r).card *
      (∏ i, (r.val i).factorial) = t.factorial := by
  classical
  obtain ⟨x, hx⟩ := realize_counts r
  let fiber := Finset.univ.filter fun y : Fin t → Fin d => unlabel y = r
  have maps (σ : Equiv.Perm (Fin t)) : x ∘ σ ∈ fiber := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hx]
    apply Subtype.ext
    funext i
    change count (x ∘ σ) i = count x i
    exact Finset.card_equiv σ (fun ℓ => by simp [Function.comp_apply])
  calc
    _ = ∑ y ∈ fiber, (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x ∘ σ = y).card := by
      symm
      apply Finset.sum_const_nat
      intro y hy
      rw [relabeling_card x y (hx.trans (Finset.mem_filter.mp hy).2.symm)]
      simp only [count_eq_of_unlabel_eq hx]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin t))).card :=
      (Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin t) => x ∘ σ)
        (fun σ _ => maps σ)).symm
    _ = t.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem stationary_unlabel (hd : 2 ≤ d) (t : ℕ) :
    pushforward (labeledStationary d t) unlabel = uniformDist (State d t) := by
  classical
  funext r
  let fiber := Finset.univ.filter fun x : Fin t → Fin d => unlabel x = r
  let p := ∏ i, (r.val i).factorial
  have hp : (fiber.card : ℝ) * (p : ℝ) = (t.factorial : ℝ) := by
    rw [← Nat.cast_mul, show fiber.card * p = t.factorial from label_fiber_card r]
  have ht : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  unfold pushforward uniformDist
  rw [state_card hd]
  calc
    _ = ∑ _x ∈ fiber, (p : ℝ) / ((t.factorial : ℝ) * ((t + d - 1).choose (d - 1) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [labeledStationary, count_eq_of_unlabel_eq (Finset.mem_filter.mp hx).2, p]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, hp, div_mul_cancel_left₀ ht]

/- The labels on an edge can be redistributed among its endpoints.
   Every other label must stay at its original vertex. -/
private abbrev legalMove (i j : Fin d) (x y : Fin t → Fin d) : Prop :=
  (∀ ℓ, (x ℓ = i ∨ x ℓ = j) ↔ (y ℓ = i ∨ y ℓ = j)) ∧
  (∀ ℓ, ¬ (x ℓ = i ∨ x ℓ = j) → y ℓ = x ℓ)

private abbrev legalCounts (i j : Fin d) (x : Fin t → Fin d) (r : State d t) : Prop :=
  (∀ v, v ≠ i → v ≠ j → r.val v = count x v) ∧
  r.val i + r.val j = count x i + count x j

private def edgeLabels (i j : Fin d) (x : Fin t → Fin d) :=
  Finset.univ.filter fun ℓ => x ℓ = i ∨ x ℓ = j

private theorem edgeLabels_card {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) :
    (edgeLabels i j x).card = count x i + count x j := by
  unfold edgeLabels count
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.mpr fun _ _ hi hj => hij (hi.symm.trans hj)

private theorem legalMove_counts {i j : Fin d} (hij : i ≠ j) {x y : Fin t → Fin d}
    (hy : legalMove i j x y) : legalCounts i j x (unlabel y) := by
  constructor
  · intro v hvi hvj
    change count y v = count x v
    unfold count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ℓ _
    by_cases h : x ℓ = i ∨ x ℓ = j
    · have hy' := (hy.1 ℓ).mp h
      grind
    · rw [hy.2 ℓ h]
  · change count y i + count y j = count x i + count x j
    rw [← edgeLabels_card hij, ← edgeLabels_card hij]
    exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (hy.1 ℓ).symm)

/- Choosing the labels assigned to i determines the entire new configuration. -/
private theorem legal_fiber_card {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d)
    (r : State d t) (hr : legalCounts i j x r) :
    ((Finset.univ.filter fun y : Fin t → Fin d => unlabel y = r).filter
      (legalMove i j x)).card = (count x i + count x j).choose (r.val i) := by
  classical
  let pick (y : Fin t → Fin d) := Finset.univ.filter fun ℓ => y ℓ = i
  let move (a : Finset (Fin t)) (ℓ : Fin t) :=
    if x ℓ = i ∨ x ℓ = j then (if ℓ ∈ a then i else j) else x ℓ
  have legal (a : Finset (Fin t)) : legalMove i j x (move a) := by
    constructor
    · intro ℓ
      by_cases h : x ℓ = i ∨ x ℓ = j
      · by_cases ha : ℓ ∈ a <;> simp [move, h, ha]
      · simp only [move, if_neg h]
    · intro ℓ h
      simp only [move, if_neg h]
  have pick_move (a : Finset (Fin t)) (ha : a ⊆ edgeLabels i j x) : pick (move a) = a := by
    ext ℓ
    by_cases h : x ℓ = i ∨ x ℓ = j
    · by_cases hℓ : ℓ ∈ a <;> simp [pick, move, h, hℓ, hij.symm]
    · have hn : ℓ ∉ a := fun hℓ => h (Finset.mem_filter.mp (ha hℓ)).2
      simp only [pick, Finset.mem_filter, Finset.mem_univ, true_and, move, if_neg h]
      exact iff_of_false (not_or.mp h).1 hn
  rw [← edgeLabels_card hij, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun y _ => pick y) (fun a _ => move a) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy, hm⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_powersetCard.mpr ⟨?_, count_eq_of_unlabel_eq (Finset.mem_filter.mp hy).2 i⟩
    intro ℓ hℓ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hm.1 ℓ).mpr (Or.inl (Finset.mem_filter.mp hℓ).2)⟩
  · intro a ha
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ha
    have hi : count (move a) i = r.val i := (congrArg Finset.card (pick_move a hsub)).trans hcard
    obtain ⟨hoff, hsum⟩ := legalMove_counts hij (legal a)
    change count (move a) i + count (move a) j = _ at hsum
    rw [hi] at hsum
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, legal a⟩
    apply Subtype.ext
    funext v
    by_cases hvi : v = i
    · subst v
      exact hi
    by_cases hvj : v = j
    · subst v
      exact Nat.add_left_cancel (hsum.trans hr.2.symm)
    exact (hoff v hvi hvj).trans (hr.1 v hvi hvj).symm
  · intro y hy
    have hm := (Finset.mem_filter.mp hy).2
    funext ℓ
    by_cases h : x ℓ = i ∨ x ℓ = j
    · rcases (hm.1 ℓ).mp h with hi | hj
      · simp [move, pick, h, hi]
      · simp [move, pick, h, hj, hij.symm]
    · simpa only [move, if_neg h] using (hm.2 ℓ h).symm
  · intro a ha
    exact pick_move a (Finset.mem_powersetCard.mp ha).1

private theorem edge_unlabel {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) (r : State d t) :
    pushforward (labeledEdgeKernel i j x) unlabel r = edgeKernel i j (unlabel x) r := by
  classical
  let fiber := Finset.univ.filter fun y : Fin t → Fin d => unlabel y = r
  let m := count x i + count x j
  let w := 1 / (((m : ℝ) + 1) * (m.choose (r.val i) : ℝ))
  have hs : pushforward (labeledEdgeKernel i j x) unlabel r =
      ∑ _y ∈ fiber.filter (legalMove i j x), w := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    have hi : count y i = r.val i := count_eq_of_unlabel_eq (Finset.mem_filter.mp hy).2 i
    simp only [labeledEdgeKernel, hi, legalMove, w, m]
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  change _ = if legalCounts i j x r then 1 / ((m : ℝ) + 1) else 0
  by_cases hr : legalCounts i j x r
  · have hle : r.val i ≤ m := (Nat.le_add_right _ _).trans_eq hr.2
    have hne : (m.choose (r.val i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    have hc : (fiber.filter (legalMove i j x)).card = m.choose (r.val i) :=
      legal_fiber_card hij x r hr
    rw [if_pos hr, hc]
    unfold w
    rw [← mul_div_assoc, mul_one, div_mul_cancel_right₀ hne, one_div]
  · have empty : fiber.filter (legalMove i j x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy, hm⟩ := Finset.mem_filter.mp hy
      apply hr
      rw [← (Finset.mem_filter.mp hy).2]
      exact legalMove_counts hij hm
    rw [if_neg hr, empty, Finset.card_empty, Nat.cast_zero, zero_mul]

private theorem chain_unlabel (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (x : Fin t → Fin d) (r : State d t) :
    pushforward (labeledChain G t x) unlabel r = kmpChain G t (unlabel x) r := by
  unfold pushforward
  simp only [labeledChain, kmpChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (((edgePairs G).card : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro e he
  exact edge_unlabel (Finset.mem_filter.mp he).2.1.ne x r

/- The incidence matrix D expresses pushforward. The one-step identity
   L D = D K propagates to every power by associativity. -/
private theorem row_pushforward {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (L : Matrix α α ℝ) (K : Matrix β β ℝ) (f : α → β)
    (step : ∀ a b, pushforward (L a) f b = K (f a) b) (x : α) (k : ℕ) :
    pushforward (rowDist L k x) f = rowDist K k (f x) := by
  let D : Matrix α β ℝ := Matrix.of fun a b => if f a = b then 1 else 0
  have right (M : Matrix α α ℝ) (a : α) (b : β) :
      (M * D) a b = pushforward (M a) f b := by
    simp only [Matrix.mul_apply, D, Matrix.of_apply, pushforward, Finset.sum_filter,
      mul_ite, mul_one, mul_zero]
  have left (N : Matrix β β ℝ) (a : α) (b : β) : (D * N) a b = N (f a) b := by
    simp [Matrix.mul_apply, D, ite_mul]
  have oneStep : L * D = D * K := by
    ext a b
    rw [right, left, step]
  have powers : L ^ k * D = D * K ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, oneStep, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  funext b
  change pushforward ((L ^ k) x) f b = (K ^ k) (f x) b
  rw [← right, powers, left]

private theorem tv_pushforward_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ ν : α → ℝ) (f : α → β) :
    tvDist (pushforward μ f) (pushforward ν f) ≤ tvDist μ ν := by
  have hbounded : BddAbove (Set.range fun A : Finset α =>
      |∑ a ∈ A, μ a - ∑ a ∈ A, ν a|) := (Set.finite_range _).bddAbove
  unfold tvDist pushforward
  refine ciSup_le fun A => ?_
  rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_fiberwise_eq_sum_filter]
  exact le_ciSup hbounded (Finset.univ.filter fun a => f a ∈ A)

/-- **Lemma 3.5** (arXiv:2609.38044, p.17 (PDF p.19)). Let `G = ([d], E)` be a connected graph on
`d ≥ 2` vertices and `t` a positive integer. Let `x ∈ Ω_G` and `r = (#_1(x), …, #_d(x)) ∈ Δ_G`.
Then for every `k ≥ 0`,
`‖M^k_KMP(r, ·) − π_KMP‖_TV ≤ ‖M^k_LKMP(x, ·) − π_LKMP‖_TV`. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hG : G.Connected) (t : ℕ) (ht : 0 < t) (x : Fin t → Fin d) (k : ℕ) :
    tvDist (rowDist (kmpChain G t) k (unlabel x)) (uniformDist (State d t)) ≤
      tvDist (rowDist (labeledChain G t) k x) (labeledStationary d t) := by
  have hrow := row_pushforward (labeledChain G t) (kmpChain G t) unlabel (chain_unlabel G) x k
  rw [← hrow, ← stationary_unlabel hd t]
  exact tv_pushforward_le _ _ unlabel
