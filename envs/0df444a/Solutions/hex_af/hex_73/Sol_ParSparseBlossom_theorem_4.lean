-- Prove2me | solution 1 for ParSparseBlossom.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:18:13.653076+00:00
-- url     : https://prove2.me/submissions/c73ced6f-7f3a-4b14-afe6-d86216b28b24

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

namespace LT4

variable {V : Type*} (W : WGraph V) (d b : ℕ → ℝ)

lemma resid_succ (D : Set V) (k : ℕ) (hk : 1 ≤ k) :
    W.alg1Resid d b D (k + 1) = W.alg1Resid d b D k \
      ⋃₀ {K | K ∈ W.touchComponents (W.alg1Resid d b D k) (b k) ∧ W.Accepted D K (d k) (b k)} := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

lemma resid_sub (D : Set V) : ∀ k, W.alg1Resid d b D k ⊆ D
  | 0 => le_refl _
  | 1 => le_refl _
  | (m + 2) => fun x hx => resid_sub D (m + 1) hx.1

lemma resid_succ_sub (D : Set V) (k : ℕ) : W.alg1Resid d b D (k + 1) ⊆ W.alg1Resid d b D k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact le_refl _
  · rw [resid_succ W d b D k h]; exact Set.diff_subset

lemma resid_anti (D : Set V) {j k : ℕ} (hjk : j ≤ k) :
    W.alg1Resid d b D k ⊆ W.alg1Resid d b D j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => exact (resid_succ_sub W d b D k).trans ih

lemma comp_sub {R : Set V} {r : ℝ} {K : Set V} (hK : K ∈ W.touchComponents R r) : K ⊆ R := by
  obtain ⟨u, hu, rfl⟩ := hK
  exact fun v hv => hv.1

lemma comp_self {R : Set V} {r : ℝ} {K : Set V} (hK : K ∈ W.touchComponents R r) :
    ∃ u ∈ K, True := by
  obtain ⟨u, hu, rfl⟩ := hK
  exact ⟨u, ⟨hu, Relation.EqvGen.refl _⟩, trivial⟩

lemma comp_eq_of_mem {R : Set V} {r : ℝ} {K : Set V} (hK : K ∈ W.touchComponents R r) {v : V}
    (hv : v ∈ K) : K = {w | w ∈ R ∧ Relation.EqvGen (W.Touch R r) v w} := by
  obtain ⟨u, hu, rfl⟩ := hK
  ext w
  constructor
  · rintro ⟨hw, huw⟩
    exact ⟨hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hv.2) huw⟩
  · rintro ⟨hw, hvw⟩
    exact ⟨hw, Relation.EqvGen.trans _ _ _ hv.2 hvw⟩

lemma comp_unique {R : Set V} {r : ℝ} {K K' : Set V} (hK : K ∈ W.touchComponents R r)
    (hK' : K' ∈ W.touchComponents R r) {v : V} (hv : v ∈ K) (hv' : v ∈ K') : K = K' := by
  rw [comp_eq_of_mem W hK hv, comp_eq_of_mem W hK' hv']

lemma comp_closed {R : Set V} {r : ℝ} {K : Set V} (hK : K ∈ W.touchComponents R r) {u v : V}
    (hu : u ∈ R) (hv : v ∈ K) (huv : DLE (W.vdist u v) r) : u ∈ K := by
  rw [comp_eq_of_mem W hK hv] at *
  refine ⟨hu, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hu, hv.1, huv⟩)⟩

lemma syn_bd (N : Set W.G.edgeSet) : W.syndrome N ∩ W.bd = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hb
  exact hx.1 hb

lemma proc_inter {D K : Set V} (hDb : D ∩ W.bd = ∅) (hKD : K ⊆ D) (r : ℝ) :
    W.procCluster K r ∩ D = K := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact hx
    · exfalso
      have : x ∈ D ∩ W.bd := ⟨hxD, hx.1⟩
      rw [hDb] at this
      exact this
  · intro hx
    exact ⟨Or.inl hx, hKD hx⟩

lemma part1 (N : Set W.G.edgeSet) :
    ∀ k, ∀ C ∈ W.alg1Clusters d b (W.syndrome N) k,
      1 ≤ k ∧ C ⊆ W.syndrome N ∪ W.bd ∧ (C ∩ W.syndrome N).Nonempty ∧
      W.ParityOK (W.syndrome N) C ∧
      W.VIsCluster (W.alg1Resid d b (W.syndrome N) k) (d k) (b k) (C ∩ W.syndrome N) := by
  intro k C hC
  obtain ⟨hk, K, hK, hacc, rfl⟩ := hC
  have hKR := comp_sub W hK
  have hKD : K ⊆ W.syndrome N := hKR.trans (resid_sub W d b _ k)
  have hint := proc_inter W (syn_bd W N) hKD (b k)
  refine ⟨hk, ?_, ?_, hacc.2, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hKD hx)
    · exact Or.inr hx.1
  · rw [hint]
    obtain ⟨u, hu, _⟩ := comp_self W hK
    exact ⟨u, hu⟩
  · rw [hint]
    refine ⟨hKR, hacc.1, ?_⟩
    intro u hu v hv huv
    exact hu.2 (comp_closed W hK hu.1 hv huv)

lemma vdist_ne_top_reach {u v : V} (h : W.vdist u v ≠ ⊤) : W.G.Reachable u v := by
  by_contra hr
  apply h
  unfold WGraph.vdist
  haveI : IsEmpty (W.G.Walk u v) := ⟨fun p => hr ⟨p⟩⟩
  exact iInf_of_empty _

lemma reach_vdist_ne_top {u v : V} (h : W.G.Reachable u v) : W.vdist u v ≠ ⊤ := by
  obtain ⟨p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ p)

lemma eqv_reach {R : Set V} {r : ℝ} {u v : V} (h : Relation.EqvGen (W.Touch R r) u v) :
    W.G.Reachable u v := by
  induction h with
  | rel x y hxy => exact vdist_ne_top_reach W hxy.2.2.1
  | refl x => exact SimpleGraph.Reachable.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma mem_H_iff {D : Set V} (hDb : D ∩ W.bd = ∅) (k : ℕ) (hk : 1 ≤ k) (v : V)
    (hv : v ∈ W.alg1Resid d b D k) :
    v ∈ ⋃₀ W.alg1Clusters d b D k ↔
      v ∈ ⋃₀ {K | K ∈ W.touchComponents (W.alg1Resid d b D k) (b k) ∧ W.Accepted D K (d k) (b k)} := by
  have hvD : v ∈ D := resid_sub W d b D k hv
  constructor
  · rintro ⟨C, ⟨_, K, hK, hacc, rfl⟩, hvC⟩
    have hKD : K ⊆ D := (comp_sub W hK).trans (resid_sub W d b D k)
    have : v ∈ W.procCluster K (b k) ∩ D := ⟨hvC, hvD⟩
    rw [proc_inter W hDb hKD] at this
    exact ⟨K, ⟨hK, hacc⟩, this⟩
  · rintro ⟨K, ⟨hK, hacc⟩, hvK⟩
    exact ⟨W.procCluster K (b k), ⟨hk, K, hK, hacc, rfl⟩, Or.inl hvK⟩

lemma hier_eq {D : Set V} (hDb : D ∩ W.bd = ∅) :
    ∀ k, 1 ≤ k → WGraph.hierResid D (W.alg1Clusters d b D) k = W.alg1Resid d b D k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 : W.alg1Clusters d b D 0 = ∅ := by
      ext C
      simp only [WGraph.alg1Clusters, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact absurd h.1 (by norm_num)
    unfold WGraph.hierResid
    simp only [Finset.range_one, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, h0,
      Set.sUnion_empty, Set.diff_empty]
    rfl
  | succ k hk ih =>
    unfold WGraph.hierResid at ih ⊢
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ← Set.diff_diff, ih,
      resid_succ W d b D k hk]
    ext v
    constructor
    · rintro ⟨hv, hv2⟩
      exact ⟨hv, fun h => hv2 ((mem_H_iff W d b hDb k hk v hv).mpr h)⟩
    · rintro ⟨hv, hv2⟩
      exact ⟨hv, fun h => hv2 ((mem_H_iff W d b hDb k hk v hv).mp h)⟩

lemma not_resid_after {D : Set V} (k : ℕ) (hk : 1 ≤ k) {K : Set V}
    (hK : K ∈ W.touchComponents (W.alg1Resid d b D k) (b k)) (hacc : W.Accepted D K (d k) (b k))
    {v : V} (hv : v ∈ K) {j : ℕ} (hj : k < j) : v ∉ W.alg1Resid d b D j := by
  intro hvj
  have h1 : v ∈ W.alg1Resid d b D (k + 1) := resid_anti W d b D hj hvj
  rw [resid_succ W d b D k hk] at h1
  exact h1.2 ⟨K, ⟨hK, hacc⟩, hv⟩

lemma hierarchy {D : Set V} (hDb : D ∩ W.bd = ∅)
    (hpart1 : ∀ k, ∀ C ∈ W.alg1Clusters d b D k,
      1 ≤ k ∧ C ⊆ D ∪ W.bd ∧ (C ∩ D).Nonempty ∧ W.ParityOK D C ∧
      W.VIsCluster (W.alg1Resid d b D k) (d k) (b k) (C ∩ D))
    (hT : ∃ K0 : ℕ, W.alg1Resid d b D (K0 + 1) = ∅) :
    W.IsHierarchy D d b (W.alg1Clusters d b D) := by
  classical
  obtain ⟨K0, hK0⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · intro k C hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpart1 k C hC
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [hier_eq W d b hDb k h1]
    exact h5
  · intro v hv
    have hex : ∃ m, v ∉ W.alg1Resid d b D (m + 1) := ⟨K0, by rw [hK0]; exact fun h => h⟩
    set m := Nat.find hex with hm
    have hm1 : v ∉ W.alg1Resid d b D (m + 1) := Nat.find_spec hex
    have hmpos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm1
      exact hm1 hv
    have hmv : v ∈ W.alg1Resid d b D m := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := Nat.find_min hex (show m' < m by omega)
      push Not at this
      rw [hm']
      exact this
    rw [resid_succ W d b D m hmpos] at hm1
    have hvU : v ∈ ⋃₀ {K | K ∈ W.touchComponents (W.alg1Resid d b D m) (b m) ∧
        W.Accepted D K (d m) (b m)} := by
      by_contra hc
      exact hm1 ⟨hmv, hc⟩
    obtain ⟨K, ⟨hK, hacc⟩, hvK⟩ := hvU
    refine ⟨(m, W.procCluster K (b m)), ⟨⟨hmpos, K, hK, hacc, rfl⟩, Or.inl hvK⟩, ?_⟩
    rintro ⟨k', C'⟩ ⟨hC', hvC'⟩
    obtain ⟨hk', K', hK', hacc', hC'eq⟩ := hC'
    simp only at hk' hK' hacc' hC'eq hvC'
    subst hC'eq
    have hK'D : K' ⊆ D := (comp_sub W hK').trans (resid_sub W d b D k')
    have hvK' : v ∈ K' := by
      have : v ∈ W.procCluster K' (b k') ∩ D := ⟨hvC', hv⟩
      rw [proc_inter W hDb hK'D] at this
      exact this
    have hkk : k' = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact not_resid_after W d b k' hk' hK' hacc' hvK' hlt (comp_sub W hK hvK)
      · exact not_resid_after W d b m hmpos hK hacc hvK hlt (comp_sub W hK' hvK')
    subst hkk
    rw [comp_unique W hK' hK hvK' hvK]
  · refine ⟨K0, fun k hk => ?_⟩
    have hR : W.alg1Resid d b D k = ∅ := by
      have := resid_anti W d b D (show K0 + 1 ≤ k by omega)
      rw [hK0] at this
      exact Set.subset_empty_iff.mp this
    ext C
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, K, hK, _, _⟩
    obtain ⟨u, hu, _⟩ := hK
    rw [hR] at hu
    exact hu

lemma even_card_filter_odd {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    Even (s.filter (fun v => Odd (f v))).card ↔ Even (∑ v ∈ s, f v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hfa : Odd (f a)
    · rw [if_pos hfa, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1),
        Nat.even_add_one, ih, Nat.even_add]
      constructor
      · intro h; exact ⟨fun h' => absurd h' (Nat.not_even_iff_odd.mpr hfa), fun h' => absurd h' h⟩
      · intro h hs; exact (Nat.not_even_iff_odd.mpr hfa) (h.2 hs)
    · rw [if_neg hfa, ih, Nat.even_add]
      have : Even (f a) := Nat.not_odd_iff_even.mp hfa
      exact ⟨fun h => ⟨fun _ => h, fun _ => this⟩, fun h => h.1 this⟩

lemma handshake [Fintype V] (N : Set W.G.edgeSet) (u0 : V)
    (hbd : ∀ x ∈ W.bd, ¬ W.G.Reachable u0 x) :
    Even (W.syndrome N ∩ {w | W.G.Reachable u0 w}).ncard := by
  classical
  set S : Finset V := Finset.univ.filter (fun v => W.G.Reachable u0 v) with hS
  set deg : V → ℕ := fun v => (Finset.univ.filter
    (fun e : W.G.edgeSet => e ∈ N ∧ v ∈ (e : Sym2 V))).card with hdeg
  have hset : W.syndrome N ∩ {w | W.G.Reachable u0 w} = ↑(S.filter (fun v => Odd (deg v))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.coe_filter, hS, Finset.mem_filter,
      Finset.mem_univ, true_and, WGraph.syndrome]
    have e1 : ({e : W.G.edgeSet | e ∈ N ∧ x ∈ (e : Sym2 V)}).ncard = deg x := by
      rw [hdeg]
      simp only
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      simp
    rw [e1]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨fun hb => hbd x hb h2, h1⟩, h2⟩
  rw [hset, Set.ncard_coe_finset, even_card_filter_odd]
  have hsum : ∑ v ∈ S, deg v = ∑ e : W.G.edgeSet,
      (if e ∈ N then (S.filter (fun v => v ∈ (e : Sym2 V))).card else 0) := by
    simp only [hdeg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with he
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [he]
    · apply Finset.sum_eq_zero
      intro v _
      simp [he]
  rw [hsum]
  apply Finset.even_sum
  intro e _
  split_ifs with he
  · obtain ⟨e', he'⟩ := e
    induction e' using Sym2.ind with
    | h a c =>
      have hadj : W.G.Adj a c := (SimpleGraph.mem_edgeSet W.G).mp he'
      have hac : a ≠ c := hadj.ne
      have hiff : W.G.Reachable u0 a ↔ W.G.Reachable u0 c :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩
      have hfil : S.filter (fun v => v ∈ (⟨s(a, c), he'⟩ : W.G.edgeSet).1) =
          S.filter (fun v => v = a ∨ v = c) := by
        ext v; simp [Sym2.mem_iff]
      simp only at hfil ⊢
      rw [hfil]
      by_cases ha : W.G.Reachable u0 a
      · have : S.filter (fun v => v = a ∨ v = c) = {a, c} := by
          ext v
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨ha, Or.inl rfl⟩
            · exact ⟨hiff.mp ha, Or.inr rfl⟩
        rw [this, Finset.card_pair hac]
        exact even_two
      · have : S.filter (fun v => v = a ∨ v = c) = ∅ := by
          ext v
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hv hv'
          rcases hv' with rfl | rfl
          · exact ha hv
          · exact ha (hiff.mpr hv)
        rw [this, Finset.card_empty]
        exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

lemma even_sUnion [Finite V] (F : Finset (Set V)) (hev : ∀ K ∈ F, Even K.ncard)
    (hdis : (F : Set (Set V)).PairwiseDisjoint id) : Even (⋃₀ (F : Set (Set V))).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert K F hK ih =>
    rw [Finset.coe_insert, Set.sUnion_insert]
    have hdis' : (F : Set (Set V)).PairwiseDisjoint id :=
      hdis.subset (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have hd : Disjoint K (⋃₀ (F : Set (Set V))) := by
      rw [Set.disjoint_sUnion_right]
      intro K' hK'
      have hne : K ≠ K' := fun h => hK (h ▸ hK')
      exact hdis (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)
        (by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hK') hne
    rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    exact (hev K (Finset.mem_insert_self _ _)).add
      (ih (fun K' hK' => hev K' (Finset.mem_insert_of_mem hK')) hdis')

lemma resid_even [Fintype V] (N : Set W.G.edgeSet) (u0 : V)
    (hbd : ∀ x ∈ W.bd, ¬ W.G.Reachable u0 x) :
    ∀ j, Even (W.alg1Resid d b (W.syndrome N) j ∩ {w | W.G.Reachable u0 w}).ncard
  | 0 => handshake W N u0 hbd
  | 1 => handshake W N u0 hbd
  | (j + 2) => by
    classical
    have ih := resid_even N u0 hbd (j + 1)
    set D := W.syndrome N with hD
    set R := W.alg1Resid d b D (j + 1) with hR
    set A := {K | K ∈ W.touchComponents R (b (j + 1)) ∧ W.Accepted D K (d (j + 1)) (b (j + 1))}
      with hA
    set Comp := {w | W.G.Reachable u0 w} with hComp
    have hR2 : W.alg1Resid d b D (j + 2) = R \ ⋃₀ A := rfl
    set F := {K | K ∈ A ∧ K ⊆ Comp} with hF
    have hFfin : F.Finite := Set.toFinite F
    have hU : (⋃₀ A) ∩ Comp = ⋃₀ F := by
      ext x
      constructor
      · rintro ⟨⟨K, hKA, hxK⟩, hxC⟩
        refine ⟨K, ⟨hKA, ?_⟩, hxK⟩
        intro y hy
        have := comp_eq_of_mem W hKA.1 hxK
        rw [this] at hy
        exact SimpleGraph.Reachable.trans hxC (eqv_reach W hy.2)
      · rintro ⟨K, ⟨hKA, hKC⟩, hxK⟩
        exact ⟨⟨K, hKA, hxK⟩, hKC hxK⟩
    have hEvenU : Even (⋃₀ F).ncard := by
      have key := even_sUnion hFfin.toFinset (fun K hK => by
        rw [Set.Finite.mem_toFinset] at hK
        obtain ⟨⟨hKc, hacc⟩, hKC⟩ := hK
        have hKD : K ⊆ D := (comp_sub W hKc).trans (resid_sub W d b D (j + 1))
        rcases hacc.2 with hbdne | hev
        · exfalso
          obtain ⟨x, hxC, hxb⟩ := hbdne
          rcases hxC with hxK | ⟨_, v, hvK, hvx⟩
          · have : x ∈ D ∩ W.bd := ⟨hKD hxK, hxb⟩
            rw [syn_bd W N] at this
            exact this
          · exact hbd x hxb (SimpleGraph.Reachable.trans (hKC hvK) (vdist_ne_top_reach W hvx.1))
        · rwa [proc_inter W (syn_bd W N) hKD] at hev) (by
        rw [Set.Finite.coe_toFinset]
        intro K hK K' hK' hne
        rw [Function.onFun, id, id, Set.disjoint_left]
        intro x hx hx'
        exact hne (comp_unique W hK.1.1 hK'.1.1 hx hx'))
      rwa [Set.Finite.coe_toFinset] at key
    have hsub : ⋃₀ F ⊆ R ∩ Comp := by
      rintro x ⟨K, ⟨hKA, hKC⟩, hxK⟩
      exact ⟨comp_sub W hKA.1 hxK, hKC hxK⟩
    have hset : (R \ ⋃₀ A) ∩ Comp = (R ∩ Comp) \ ⋃₀ F := by
      rw [← hU]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_diff]
      tauto
    rw [hR2, hset, Set.ncard_diff hsub (Set.toFinite _)]
    exact (Nat.even_sub (Set.ncard_le_ncard hsub (Set.toFinite _))).mpr
      ⟨fun _ => hEvenU, fun _ => ih⟩

lemma terminates [Fintype V] (N : Set W.G.edgeSet) (hsc : ScaleSeq d b)
    (hdiv : Tendsto d atTop atTop) : ∃ K0 : ℕ, W.alg1Resid d b (W.syndrome N) (K0 + 1) = ∅ := by
  classical
  set D := W.syndrome N with hD
  set M : ℝ := ∑ u : V, ∑ v : V, (W.vdist u v).toReal with hMdef
  have hM : ∀ u v, (W.vdist u v).toReal ≤ M := fun u v => by
    have h1 : (W.vdist u v).toReal ≤ ∑ v' : V, (W.vdist u v').toReal :=
      Finset.single_le_sum (f := fun v' => (W.vdist u v').toReal)
        (fun v' _ => ENNReal.toReal_nonneg) (Finset.mem_univ v)
    have h2 : ∑ v' : V, (W.vdist u v').toReal ≤ M :=
      Finset.single_le_sum (f := fun u' => ∑ v' : V, (W.vdist u' v').toReal)
        (fun u' _ => Finset.sum_nonneg (fun v' _ => ENNReal.toReal_nonneg)) (Finset.mem_univ u)
    linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hdiv.eventually_ge_atTop (2 * M + 1))
  set k0 := N0 + 1 with hk0def
  have hk0 : 1 ≤ k0 := by omega
  have hdk : 2 * M + 1 ≤ d k0 := hN0 k0 (by omega)
  have hbk : d k0 ≤ b k0 := (hsc.2 k0 hk0).2
  refine ⟨k0, ?_⟩
  rw [resid_succ W d b D k0 hk0]
  ext v
  simp only [Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hv
  set R := W.alg1Resid d b D k0 with hR
  set K := {w | w ∈ R ∧ Relation.EqvGen (W.Touch R (b k0)) v w} with hK
  have hKc : K ∈ W.touchComponents R (b k0) := ⟨v, hv, rfl⟩
  have hvK : v ∈ K := ⟨hv, Relation.EqvGen.refl _⟩
  refine ⟨K, ⟨hKc, ?_, ?_⟩, hvK⟩
  · intro x hx y hy
    have hr : W.G.Reachable x y :=
      eqv_reach W (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx.2) hy.2)
    exact ⟨reach_vdist_ne_top W hr, by linarith [hM x y]⟩
  · by_cases hbd : ∃ x ∈ W.bd, W.G.Reachable v x
    · obtain ⟨x, hxb, hvx⟩ := hbd
      left
      exact ⟨x, Or.inr ⟨hxb, v, hvK, reach_vdist_ne_top W hvx, by linarith [hM v x]⟩, hxb⟩
    · push Not at hbd
      right
      have hKD : K ⊆ D := (comp_sub W hKc).trans (resid_sub W d b D k0)
      rw [proc_inter W (syn_bd W N) hKD]
      have hKeq : K = R ∩ {w | W.G.Reachable v w} := by
        ext w
        constructor
        · rintro ⟨hw, hvw⟩
          exact ⟨hw, eqv_reach W hvw⟩
        · rintro ⟨hw, hvw⟩
          exact ⟨hw, Relation.EqvGen.rel _ _ ⟨hv, hw, reach_vdist_ne_top W hvw, by linarith [hM v w]⟩⟩
      rw [hKeq]
      exact resid_even W d b N v hbd k0

end LT4

theorem solution {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dV bV : ℕ → ℝ) (hsc : ScaleSeq dV bV)
    (N : Set W.G.edgeSet) (hD : (W.syndrome N).Nonempty) :
    (∀ k, ∀ C ∈ W.alg1Clusters dV bV (W.syndrome N) k,
      1 ≤ k ∧ C ⊆ W.syndrome N ∪ W.bd ∧ (C ∩ W.syndrome N).Nonempty ∧
      W.ParityOK (W.syndrome N) C ∧
      W.VIsCluster (W.alg1Resid dV bV (W.syndrome N) k) (dV k) (bV k) (C ∩ W.syndrome N)) ∧
    (Tendsto dV atTop atTop →
      (∃ K : ℕ, W.alg1Resid dV bV (W.syndrome N) (K + 1) = ∅) ∧
      W.IsHierarchy (W.syndrome N) dV bV (W.alg1Clusters dV bV (W.syndrome N))) :=
  ⟨LT4.part1 W dV bV N, fun hdiv => ⟨LT4.terminates W dV bV N hsc hdiv,
    LT4.hierarchy W dV bV (LT4.syn_bd W N) (LT4.part1 W dV bV N)
      (LT4.terminates W dV bV N hsc hdiv)⟩⟩
