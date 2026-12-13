-- Prove2me | solution 1 for KMPMixing.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-13T16:41:21.747569+00:00
-- url     : https://prove2.me/submissions/f28911da-87ed-4e79-bbfe-36b8f6fcfd96

import Definitions.hex_ea.hex_4e.Def_KMPMixing_labeledChain
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max

open MarkovMixing
open Relation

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

/- On each count fiber, the factorial weight cancels the number of
   labelings. The sum of the unnormalized weights is therefore t! times
   the number of count vectors. -/
private theorem weight_sum (hd : 2 ≤ d) (t : ℕ) :
    (∑ x : Fin t → Fin d, ∏ i, (count x i).factorial) =
      t.factorial * (t + d - 1).choose (d - 1) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (@unlabel d t)]
  calc
    _ = ∑ _r : State d t, t.factorial := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← label_fiber_card r]
      apply Finset.sum_const_nat
      intro x hx
      simp only [count_eq_of_unlabel_eq (Finset.mem_filter.mp hx).2]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, state_card hd, smul_eq_mul, Nat.mul_comm]

private theorem normalizer_pos (d t : ℕ) :
    0 < (t.factorial : ℝ) * ((t + d - 1).choose (d - 1) : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

private theorem labeled_pos (x : Fin t → Fin d) : 0 < labeledStationary d t x := by
  unfold labeledStationary
  exact div_pos (Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _))
    (normalizer_pos d t)

private theorem labeled_dist (hd : 2 ≤ d) (t : ℕ) : IsDist (labeledStationary d t) := by
  refine ⟨fun x => (labeled_pos x).le, ?_⟩
  unfold labeledStationary
  rw [← Finset.sum_div, ← Nat.cast_sum, weight_sum hd, Nat.cast_mul]
  exact div_self (normalizer_pos d t).ne'

/- A move on {i,j} keeps the set of labels on the edge fixed and leaves
   each label outside it at its original vertex. -/
private abbrev legalMove (i j : Fin d) (x y : Fin t → Fin d) : Prop :=
  (∀ ℓ, (x ℓ = i ∨ x ℓ = j) ↔ (y ℓ = i ∨ y ℓ = j)) ∧
  (∀ ℓ, ¬ (x ℓ = i ∨ x ℓ = j) → y ℓ = x ℓ)

private theorem legal_symm {i j : Fin d} {x y : Fin t → Fin d}
    (h : legalMove i j x y) : legalMove i j y x :=
  ⟨fun ℓ => (h.1 ℓ).symm, fun ℓ hn => (h.2 ℓ (fun he => hn ((h.1 ℓ).mp he))).symm⟩

private def edgeLabels (i j : Fin d) (x : Fin t → Fin d) :=
  Finset.univ.filter fun ℓ => x ℓ = i ∨ x ℓ = j

private theorem edgeLabels_card {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) :
    (edgeLabels i j x).card = count x i + count x j := by
  unfold edgeLabels count
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.mpr fun _ _ hi hj => hij (hi.symm.trans hj)

private theorem legal_counts {i j : Fin d} (hij : i ≠ j) {x y : Fin t → Fin d}
    (hy : legalMove i j x y) :
    (∀ v, v ≠ i → v ≠ j → count y v = count x v) ∧
      count y i + count y j = count x i + count x j := by
  constructor
  · intro v hvi hvj
    unfold count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ℓ _
    by_cases h : x ℓ = i ∨ x ℓ = j
    · have hy' := (hy.1 ℓ).mp h
      grind
    · rw [hy.2 ℓ h]
  · rw [← edgeLabels_card hij, ← edgeLabels_card hij]
    exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (hy.1 ℓ).symm)

/- For a fixed split a, the legal outcomes correspond bijectively to
   the a-element subsets of the labels currently on the edge. -/
private theorem split_card {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) (a : ℕ) :
    ((Finset.univ.filter (legalMove i j x)).filter fun y => count y i = a).card =
      (count x i + count x j).choose a := by
  classical
  let pick (y : Fin t → Fin d) := Finset.univ.filter fun ℓ => y ℓ = i
  let move (s : Finset (Fin t)) (ℓ : Fin t) :=
    if x ℓ = i ∨ x ℓ = j then (if ℓ ∈ s then i else j) else x ℓ
  have legal (s : Finset (Fin t)) : legalMove i j x (move s) := by
    constructor
    · intro ℓ
      by_cases h : x ℓ = i ∨ x ℓ = j
      · by_cases hs : ℓ ∈ s <;> simp [move, h, hs]
      · simp only [move, if_neg h]
    · intro ℓ h
      simp only [move, if_neg h]
  have pick_move (s : Finset (Fin t)) (hs : s ⊆ edgeLabels i j x) : pick (move s) = s := by
    ext ℓ
    by_cases h : x ℓ = i ∨ x ℓ = j
    · by_cases hℓ : ℓ ∈ s <;> simp [pick, move, h, hℓ, hij.symm]
    · have hn : ℓ ∉ s := fun hℓ => h (Finset.mem_filter.mp (hs hℓ)).2
      simp only [pick, Finset.mem_filter, Finset.mem_univ, true_and, move, if_neg h]
      exact iff_of_false (not_or.mp h).1 hn
  rw [← edgeLabels_card hij, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun y _ => pick y) (fun s _ => move s) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy, ha⟩ := Finset.mem_filter.mp hy
    have hm := (Finset.mem_filter.mp hy).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ha⟩
    intro ℓ hℓ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hm.1 ℓ).mpr (Or.inl (Finset.mem_filter.mp hℓ).2)⟩
  · intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, legal s⟩,
      (congrArg Finset.card (pick_move s hsub)).trans hcard⟩
  · intro y hy
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    funext ℓ
    by_cases h : x ℓ = i ∨ x ℓ = j
    · rcases (hm.1 ℓ).mp h with hi | hj
      · simp [move, pick, h, hi]
      · simp [move, pick, h, hj, hij.symm]
    · simpa only [move, if_neg h] using (hm.2 ℓ h).symm
  · intro s hs
    exact pick_move s (Finset.mem_powersetCard.mp hs).1

private theorem edge_sum_one {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) :
    ∑ y, labeledEdgeKernel i j x y = 1 := by
  classical
  let m := count x i + count x j
  let S := Finset.univ.filter (legalMove i j x)
  let w (a : ℕ) := 1 / (((m : ℝ) + 1) * (m.choose a : ℝ))
  have maps : ∀ y ∈ S, count y i ∈ Finset.range (m + 1) := by
    intro y hy
    have hm := (legal_counts hij (Finset.mem_filter.mp hy).2).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq hm))
  calc
    _ = ∑ y ∈ S, w (count y i) := by
      simp only [S, Finset.sum_filter, labeledEdgeKernel, w, m, legalMove]
    _ = ∑ a ∈ Finset.range (m + 1), ∑ _y ∈ S.filter (fun y => count y i = a), w a :=
      (Finset.sum_fiberwise_of_maps_to' (g := fun y => count y i) maps w).symm
    _ = ∑ _a ∈ Finset.range (m + 1), 1 / ((m : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hn : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
      rw [Finset.sum_const, nsmul_eq_mul, split_card hij]
      unfold w
      rw [← mul_div_assoc, mul_one, div_mul_cancel_right₀ hn, one_div]
    _ = 1 := by
      have hn : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one,
        one_div, mul_inv_cancel₀ hn]

/- Multiplying the factorial weight by the number of choices at i
   combines the two endpoint factorials into the factorial of their sum. -/
private theorem weight_factor {i j : Fin d} (hij : i ≠ j) (x : Fin t → Fin d) :
    (∏ v, (count x v).factorial) * (count x i + count x j).choose (count x i) =
      (count x i + count x j).factorial *
        ∏ v ∈ (Finset.univ.erase i).erase j, (count x v).factorial := by
  have hp : (count x i + count x j).choose (count x i) *
      (count x i).factorial * (count x j).factorial = (count x i + count x j).factorial := by
    simpa [Nat.add_comm, Nat.mul_right_comm] using
      Nat.add_choose_mul_factorial_mul_factorial (count x j) (count x i)
  rw [← Finset.mul_prod_erase _ (fun v => (count x v).factorial) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun v => (count x v).factorial)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩), ← hp]
  ac_rfl

private theorem balance_fraction {w z a b : ℝ} (u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : w * a = z * b) : w / u * (1 / (v * b)) = z / u * (1 / (v * a)) := by
  have reduce (x q : ℝ) : x / u * (1 / (v * q)) = (x / q) / (u * v) := by
    rw [div_mul_div_comm, mul_one, ← mul_assoc, div_mul_eq_div_div_swap]
  rw [reduce, reduce, (div_eq_div_iff hb ha).mpr he]

private theorem edge_balance {i j : Fin d} (hij : i ≠ j) (x y : Fin t → Fin d) :
    labeledStationary d t x * labeledEdgeKernel i j x y =
      labeledStationary d t y * labeledEdgeKernel i j y x := by
  unfold labeledEdgeKernel
  by_cases h : legalMove i j x y
  · obtain ⟨hoff, hs⟩ := legal_counts hij h
    let m := count x i + count x j
    have hw : (∏ v, (count x v).factorial) * m.choose (count x i) =
        (∏ v, (count y v).factorial) * m.choose (count y i) := by
      have hy := weight_factor hij y
      rw [hs] at hy
      rw [weight_factor hij x, hy]
      apply congrArg ((count x i + count x j).factorial * ·)
      apply Finset.prod_congr rfl
      intro v hv
      obtain ⟨hvj, hvi⟩ := Finset.mem_erase.mp hv
      rw [hoff v (Finset.mem_erase.mp hvi).1 hvj]
    have hx : count x i ≤ m := Nat.le_add_right _ _
    have hy : count y i ≤ m := (Nat.le_add_right _ _).trans_eq hs
    rw [if_pos h, if_pos (legal_symm h), hs]
    unfold labeledStationary
    refine balance_fraction _ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hx).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hy).ne') ?_
    rw [← Nat.cast_mul, ← Nat.cast_mul, hw]
  · rw [if_neg h, if_neg (fun h' => h (legal_symm h')), mul_zero, mul_zero]

private theorem edge_nonneg (i j : Fin d) (x y : Fin t → Fin d) :
    0 ≤ labeledEdgeKernel i j x y := by
  unfold labeledEdgeKernel
  split
  · positivity
  · exact le_rfl

private theorem edge_positive {i j : Fin d} (hij : i ≠ j) {x y : Fin t → Fin d}
    (h : legalMove i j x y) : 0 < labeledEdgeKernel i j x y := by
  rw [labeledEdgeKernel, if_pos h, ← (legal_counts hij h).2]
  exact div_pos one_pos (mul_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))))

variable {G : SimpleGraph (Fin d)} [DecidableRel G.Adj]

private theorem edges_nonempty (hd : 2 ≤ d) (hG : G.Connected) : (edgePairs G).Nonempty := by
  have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hd)
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨j, h⟩ := hG.preconnected.exists_adj_of_nontrivial i
  rcases lt_or_gt_of_ne h.ne with hlt | hgt
  · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h⟩⟩
  · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h.symm⟩⟩

private theorem chain_entry (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (r s : Fin t → Fin d) :
    labeledChain G t r s =
      ((edgePairs G).card : ℝ)⁻¹ * ∑ e ∈ edgePairs G, labeledEdgeKernel e.1 e.2 r s := by
  simp only [labeledChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private theorem chain_stochastic (hne : (edgePairs G).Nonempty) (t : ℕ) :
    IsStochastic (labeledChain G t) := by
  constructor
  · intro r s
    rw [chain_entry]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => edge_nonneg _ _ _ _)
  · intro r
    have hn : ((edgePairs G).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    simp only [chain_entry]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h : ∑ e ∈ edgePairs G, ∑ s, labeledEdgeKernel e.1 e.2 r s = ∑ _e ∈ edgePairs G, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      exact edge_sum_one (Finset.mem_filter.mp he).2.1.ne r
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]

private theorem chain_balance (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (t : ℕ) :
    DetailedBalance (labeledChain G t) (labeledStationary d t) := by
  intro x y
  rw [chain_entry, chain_entry, mul_left_comm (labeledStationary d t x),
    mul_left_comm (labeledStationary d t y)]
  apply congrArg (((edgePairs G).card : ℝ)⁻¹ * ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact edge_balance (Finset.mem_filter.mp he).2.1.ne x y

private theorem move_pos {i j : Fin d} (hadj : G.Adj i j) {x y : Fin t → Fin d}
    (h : legalMove i j x y) : 0 < labeledChain G t x y := by
  have step {a b : Fin d} (he : G.Adj a b) (hab : a < b)
      (hm : legalMove a b x y) : 0 < labeledChain G t x y := by
    have mem : (a, b) ∈ edgePairs G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, he⟩
    rw [chain_entry]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, mem⟩))) ?_
    exact Finset.sum_pos' (fun _ _ => edge_nonneg _ _ _ _)
      ⟨(a, b), mem, edge_positive hab.ne hm⟩
  rcases lt_or_gt_of_ne hadj.ne with hij | hji
  · exact step hadj hij h
  · exact step hadj.symm hji (by simpa only [legalMove, or_comm] using h)

private abbrev canMove (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (x y : Fin t → Fin d) :=
  ReflTransGen (fun a b => 0 < labeledChain G t a b) x y

/- Carry one chosen label along a graph path. Every other label stays
   fixed, even if it is at a vertex of the path. -/
private theorem move_one (hG : G.Connected) (x : Fin t → Fin d) (ℓ : Fin t) (v : Fin d) :
    canMove G x (Function.update x ℓ v) := by
  have path := (SimpleGraph.reachable_iff_reflTransGen (G := G) (x ℓ) v).mp
    (hG.preconnected (x ℓ) v)
  induction path with
  | refl => rw [Function.update_eq_self]
  | tail _ he ih =>
    refine ih.tail (move_pos he ?_)
    constructor
    · intro k
      by_cases h : k = ℓ
      · subst k
        simp
      · simp only [Function.update_of_ne h]
    · intro k hk
      by_cases h : k = ℓ
      · subst k
        simp at hk
      · simp only [Function.update_of_ne h]

private theorem move_all (hG : G.Connected) (x y : Fin t → Fin d) : canMove G x y := by
  have go (A : Finset (Fin t)) (z : Fin t → Fin d) (h : ∀ k, k ∉ A → z k = y k) :
      canMove G z y := by
    induction A using Finset.induction_on generalizing z with
    | empty => rw [show z = y from funext fun k => h k (Finset.notMem_empty _)]
    | @insert ℓ A _ ih =>
      refine (move_one hG z ℓ (y ℓ)).trans (ih _ ?_)
      intro k hk
      by_cases he : k = ℓ
      · subst k
        rw [Function.update_self]
      · rw [Function.update_of_ne he]
        exact h k (by simp [he, hk])
  exact go Finset.univ x fun k hk => (hk (Finset.mem_univ k)).elim

section FiniteChain

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}

private theorem power_nonneg (h : IsStochastic P) (k : ℕ) (x y : V) :
    0 ≤ (P ^ k) x y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (h.1 i y)

private theorem path_positive (h : IsStochastic P) {x y : V}
    (hp : ReflTransGen (fun a b => 0 < P a b) x y) : ∃ k : ℕ, 0 < (P ^ k) x y := by
  induction hp with
  | refl => exact ⟨0, by simp⟩
  | @tail z y _ hzy ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (power_nonneg h k x i) (h.1 i y))
      ⟨z, Finset.mem_univ _, mul_pos hk hzy⟩

private theorem loops_aperiodic (h : ∀ x, 0 < P x x) : Aperiodic P := by
  intro x
  have h1 : 1 ∈ returnSet P x := ⟨le_rfl, by simpa using h x⟩
  have he : {n : ℕ | ∀ k ∈ returnSet P x, n ∣ k} = {1} := by
    ext n
    exact ⟨fun hn => Nat.dvd_one.mp (hn 1 h1), fun hn k _ => by
      change n = 1 at hn
      rw [hn]
      exact one_dvd _⟩
  rw [period, he, csSup_singleton]

omit [DecidableEq V] in
private theorem stationary_of_balance (h : IsStochastic P) {π : V → ℝ}
    (hπ : IsDist π) (hb : DetailedBalance P π) : IsStationary P π := by
  refine ⟨hπ, ?_⟩
  funext x
  rw [Matrix.vecMul_apply_eq_sum]
  calc
    _ = ∑ i, π x * P x i := Finset.sum_congr rfl fun i _ => hb i x
    _ = _ := by rw [← Finset.mul_sum, h.2, mul_one]

private theorem stationary_pow {μ : V → ℝ} (hμ : IsStationary P μ) (k : ℕ) (z : V) :
    ∑ i, μ i * (P ^ k) i z = μ z := by
  have hp : Matrix.vecMul μ (P ^ k) = μ := by
    induction k with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hμ.2]
  exact congrFun hp z

/- At a maximizer of μ/π, stationarity rules out a strict inequality
   anywhere that can reach the maximizer in finitely many steps. -/
private theorem stationary_unique [Nonempty V] (h : IsStochastic P)
    (hir : MarkovMixing.Irreducible P) {π : V → ℝ} (hπ : IsStationary P π)
    (hpos : ∀ i, 0 < π i) (μ : V → ℝ) (hμ : IsStationary P μ) : μ = π := by
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun i => μ i / π i)
    Finset.univ_nonempty
  let c := μ z / π z
  have bound (i) : μ i ≤ c * π i := (div_le_iff₀ (hpos i)).mp (hz i (Finset.mem_univ _))
  have heq (x) : μ x = c * π x := by
    by_contra hne
    obtain ⟨k, hk⟩ := hir x z
    have hlt : (∑ i, μ i * (P ^ k) i z) < ∑ i, c * π i * (P ^ k) i z :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (bound i) (power_nonneg h k i z))
        ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_right ((bound x).lt_of_ne hne) hk⟩
    simp only [mul_assoc c, ← Finset.mul_sum, stationary_pow hμ, stationary_pow hπ] at hlt
    exact hlt.ne (div_mul_cancel₀ _ (hpos z).ne').symm
  have hc : (∑ i, μ i) = ∑ i, c * π i := Finset.sum_congr rfl fun i _ => heq i
  rw [hμ.1.2, ← Finset.mul_sum, hπ.1.2, mul_one] at hc
  funext x
  rw [heq, ← hc, one_mul]

end FiniteChain

/-- **Lemma 3.4** (arXiv:2609.38044, p.16 (PDF p.18)). Let `G = ([d], E)` be a connected graph on
`d ≥ 2` vertices and `t` a positive integer. The labeled KMP chain is irreducible and aperiodic.
Moreover, it is reversible with respect to the probability distribution
`π_LKMP(x) = ∏_{i=1}^d #_i(x)! / (t! · C(t + d − 1, d − 1))` on `Ω_G = [d]^t`. In particular,
`π_LKMP` is the unique stationary distribution of `M^{(t,G)}_LKMP`.

**Formalization Note** "Markov chain" in Definition 3.3 includes that `M` is a transition
matrix (clause `IsStochastic`); "probability distribution" is the clause `IsDist`. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hG : G.Connected) (t : ℕ) (ht : 0 < t) :
    IsStochastic (labeledChain G t) ∧
    MarkovMixing.Irreducible (labeledChain G t) ∧
    Aperiodic (labeledChain G t) ∧
    IsDist (labeledStationary d t) ∧
    DetailedBalance (labeledChain G t) (labeledStationary d t) ∧
    IsStationary (labeledChain G t) (labeledStationary d t) ∧
    ∀ μ : (Fin t → Fin d) → ℝ, IsStationary (labeledChain G t) μ → μ = labeledStationary d t := by
  have hne := edges_nonempty hd hG
  have hst := chain_stochastic hne t
  obtain ⟨⟨a, b⟩, he⟩ := hne
  have hab : G.Adj a b := (Finset.mem_filter.mp he).2.2
  have hir : MarkovMixing.Irreducible (labeledChain G t) :=
    fun x y => path_positive hst (move_all hG x y)
  have haper : Aperiodic (labeledChain G t) :=
    loops_aperiodic fun _ => move_pos hab ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
  have hdist := labeled_dist hd t
  have hbal := chain_balance G t
  have hstat := stationary_of_balance hst hdist hbal
  have : Nonempty (Fin t → Fin d) := ⟨fun _ => a⟩
  exact ⟨hst, hir, haper, hdist, hbal, hstat, stationary_unique hst hir hstat labeled_pos⟩
