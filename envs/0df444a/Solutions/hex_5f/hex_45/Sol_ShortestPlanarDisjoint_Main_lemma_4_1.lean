-- Prove2me | solution 1 for ShortestPlanarDisjoint.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:56:59.874597+00:00
-- url     : https://prove2.me/submissions/2daaf261-16ea-46bf-bb00-97e7a7c8b9ff

import Mathlib
import Definitions.hex_27.hex_88.Def_ShortestPlanarDisjoint_Main_Isolation
import Definitions.hex_59.hex_f4.Def_RobertsonSeymour1986_GM5_IsPlanar

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.I41

open SimpleGraph

theorem path_unique {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p q : G.Walk a b), p.IsPath → q.IsPath →
      (∀ x ∈ p.support, ∀ y, s(x, y) ∈ q.edges → s(x, y) ∈ p.edges) → p = q := by
  intro a b p
  induction p with
  | nil =>
    intro q _ hq _
    exact ((SimpleGraph.Walk.isPath_iff_eq_nil (p := q)).1 hq).symm
  | @cons a w b h p' ih =>
    intro q hp hq H
    cases q with
    | nil => exact absurd hp.support_nodup (by simp_all [SimpleGraph.Walk.support_cons])
    | @cons _ w2 _ h2 q' =>
      have hpc := hp
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      have hmem : s(a, w2) ∈ (SimpleGraph.Walk.cons h2 q').edges := by simp
      have h3 := H a (by simp) w2 hmem
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h3
      have hww : w2 = w := by
        rcases h3 with h3 | h3
        · rcases Sym2.eq_iff.1 h3 with ⟨_, e⟩ | ⟨e1, e2⟩
          · exact e
          · exact absurd e1.symm (G.ne_of_adj h.symm)
        · exfalso
          exact hp.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h3)
      subst hww
      have : q' = p' ∨ True := Or.inr trivial
      have key : p' = q' := by
        refine ih q' hp.1 hq.1 ?_
        intro x hx y hy
        have h4 := H x (by simp [hx]) y (by simp [hy])
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h4
        rcases h4 with h4 | h4
        · exfalso
          rcases Sym2.eq_iff.1 h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact hp.2 (e1 ▸ hx)
          · subst e2
            exact hq.2 (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hy)
        · exact h4
      subst key
      rfl

end ShortestPlanarDisjoint.Main.Dev.I41
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.I41

open Finset

section
variable {E ι : Type*} [Fintype E] [DecidableEq E] (φ : ι → Finset E) (c : E → ℕ) {R : ℕ}

def W (r : E → Fin R) (x : ι) : ℕ := ∑ e ∈ φ x, (c e + (r e : ℕ))

def IsMin (r : E → Fin R) (x : ι) : Prop := ∀ y, W φ c r x ≤ W φ c r y

def Amb (e : E) (r : E → Fin R) : Prop :=
  ∃ x y, e ∈ φ x ∧ e ∉ φ y ∧ IsMin φ c r x ∧ IsMin φ c r y

theorem W_shift (r r' : E → Fin R) (e : E) (hoff : ∀ e', e' ≠ e → r e' = r' e') (x : ι) (hx : e ∈ φ x) :
    W φ c r' x + (r e : ℕ) = W φ c r x + (r' e : ℕ) := by
  unfold W
  rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase (φ x) _ hx]
  have : ∑ a ∈ (φ x).erase e, (c a + (r' a : ℕ)) = ∑ a ∈ (φ x).erase e, (c a + (r a : ℕ)) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hoff a (Finset.ne_of_mem_erase ha)]
  rw [this]; ring

theorem W_off (r r' : E → Fin R) (e : E) (hoff : ∀ e', e' ≠ e → r e' = r' e') (y : ι) (hy : e ∉ φ y) :
    W φ c r' y = W φ c r y := by
  unfold W
  apply Finset.sum_congr rfl
  intro a ha
  rw [hoff a (fun h => hy (h ▸ ha))]

theorem amb_inj_aux (r r' : E → Fin R) (e : E) (hoff : ∀ e', e' ≠ e → r e' = r' e')
    (h : Amb φ c e r) (h' : Amb φ c e r') (hlt : (r e : ℕ) < r' e) : False := by
  obtain ⟨x, y, hx, hy, mx, my⟩ := h
  obtain ⟨x', y', hx', hy', mx', my'⟩ := h'
  have s1 := W_shift φ c r r' e hoff x hx
  have s2 := W_shift φ c r r' e hoff x' hx'
  have s3 := W_off φ c r r' e hoff y hy
  have s4 := W_off φ c r r' e hoff y' hy'
  have a1 := mx x'      -- W r x ≤ W r x'
  have a2 := my x       -- W r y ≤ W r x
  have a3 := mx y       -- W r x ≤ W r y
  have b1 := mx' x      -- W r' x' ≤ W r' x
  have b2 := my' y      -- W r' y' ≤ W r' y
  have b3 := mx' y'     -- W r' x' ≤ W r' y'
  have b4 := my' x'     -- W r' y' ≤ W r' x'
  omega

theorem amb_eq (r r' : E → Fin R) (e : E) (hoff : ∀ e', e' ≠ e → r e' = r' e')
    (h : Amb φ c e r) (h' : Amb φ c e r') : r = r' := by
  have : r e = r' e := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (r e : ℕ) ≠ r' e) with hl | hl
    · exact amb_inj_aux φ c r r' e hoff h h' hl
    · exact amb_inj_aux φ c r' r e (fun e' he' => (hoff e' he').symm) h' h hl
  funext e'
  by_cases he : e' = e
  · subst he; exact this
  · exact hoff e' he

end

open scoped Classical in
theorem isolation {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [Nonempty ι]
    (φ : ι → Finset E) (hφ : Function.Injective φ) (c : E → ℕ) (R : ℕ) :
    Fintype.card E * R ^ (Fintype.card E - 1) +
      (Finset.univ.filter (fun r : E → Fin R => ∃! x, IsMin φ c r x)).card ≥ R ^ Fintype.card E := by
  classical
  have hbad : (Finset.univ.filter (fun r : E → Fin R => ¬ ∃! x, IsMin φ c r x)) ⊆
      Finset.univ.biUnion (fun e => Finset.univ.filter (fun r : E → Fin R => Amb φ c e r)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    obtain ⟨x0, hx0⟩ := Finite.exists_min (W φ c r)
    have hx0' : IsMin φ c r x0 := hx0
    have : ∃ y, IsMin φ c r y ∧ y ≠ x0 := by
      by_contra hno
      push_neg at hno
      exact hr ⟨x0, hx0', fun y hy => hno y hy⟩
    obtain ⟨y0, hy0, hne⟩ := this
    have hφne : φ x0 ≠ φ y0 := fun h => hne (hφ h).symm
    by_contra hnone
    push_neg at hnone
    apply hφne
    ext e
    constructor
    · intro he; by_contra hn; exact hnone e ⟨x0, y0, he, hn, hx0', hy0⟩
    · intro he; by_contra hn; exact hnone e ⟨y0, x0, he, hn, hy0, hx0'⟩
  have hamb : ∀ e, (Finset.univ.filter (fun r : E → Fin R => Amb φ c e r)).card ≤ R ^ (Fintype.card E - 1) := by
    intro e
    have : (Finset.univ.filter (fun r : E → Fin R => Amb φ c e r)).card ≤
        Fintype.card ({e' : E // e' ≠ e} → Fin R) := by
      apply Finset.card_le_card_of_injOn (fun r (e' : {e' : E // e' ≠ e}) => r e'.1)
      · intro r _; simp
      · intro r hr r' hr' hrr
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr hr'
        exact amb_eq φ c r r' e (fun e' he' => congrFun hrr ⟨e', he'⟩) hr hr'
    simpa [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin] using this
  have h1 : (Finset.univ.filter (fun r : E → Fin R => ¬ ∃! x, IsMin φ c r x)).card ≤
      Fintype.card E * R ^ (Fintype.card E - 1) := by
    calc _ ≤ (Finset.univ.biUnion (fun e => Finset.univ.filter (fun r : E → Fin R => Amb φ c e r))).card :=
          Finset.card_le_card hbad
      _ ≤ ∑ e : E, (Finset.univ.filter (fun r : E → Fin R => Amb φ c e r)).card := Finset.card_biUnion_le
      _ ≤ ∑ e : E, R ^ (Fintype.card E - 1) := Finset.sum_le_sum (fun e _ => hamb e)
      _ = _ := by simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (E → Fin R)))
    (fun r : E → Fin R => ∃! x, IsMin φ c r x)
  rw [Finset.card_univ] at h2
  simp only [Fintype.card_fun, Fintype.card_fin] at h2
  omega

end ShortestPlanarDisjoint.Main.Dev.I41
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main.Dev.I41

open SimpleGraph
open scoped Classical
noncomputable section

variable {n k : ℕ} {I : RoutingInput n k}

/-- the set of edges used by a linkage -/
def usedEdges (L : Linkage I) : Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun i => (L.path i).edges.toFinset

theorem usedEdges_mem (L : Linkage I) (e : Sym2 (Fin n)) :
    e ∈ usedEdges L ↔ ∃ i, e ∈ (L.path i).edges := by
  simp [usedEdges]

theorem usedEdges_sub (L : Linkage I) : ∀ e ∈ usedEdges L, e ∈ I.graph.edgeSet := by
  intro e he
  obtain ⟨i, hi⟩ := (usedEdges_mem L e).1 he
  exact (L.path i).edges_subset_edgeSet hi

def phi (L : Linkage I) : Finset I.Edge := (usedEdges L).subtype (· ∈ I.graph.edgeSet)

theorem costWith_eq (L : Linkage I) (w : Sym2 (Fin n) → ℕ) :
    L.costWith w = ∑ e ∈ phi L, w e.1 := by
  classical
  have h1 : ∑ e ∈ phi L, w e.1 = ∑ e ∈ usedEdges L, w e :=
    Finset.sum_subtype_of_mem (p := fun x => x ∈ I.graph.edgeSet) w (usedEdges_sub L)
  rw [h1]
  unfold usedEdges
  rw [Finset.sum_biUnion]
  · unfold Linkage.costWith
    apply Finset.sum_congr rfl
    intro i _
    rw [List.sum_toFinset _ (L.simple i).isTrail.edges_nodup]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [List.mem_toFinset] at he he'
    induction e using Sym2.ind with
    | _ x y =>
      have hx := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
      have hx' := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he'
      exact L.disjoint i j hij hx hx'

theorem phi_inj : Function.Injective (phi (I := I)) := by
  intro L L' h
  have hU : usedEdges L = usedEdges L' := by
    unfold phi at h
    ext e
    constructor
    · intro he
      have : (⟨e, usedEdges_sub L e he⟩ : I.Edge) ∈ (usedEdges L).subtype (· ∈ I.graph.edgeSet) := by
        simp [he]
      rw [h] at this
      simpa using this
    · intro he
      have : (⟨e, usedEdges_sub L' e he⟩ : I.Edge) ∈ (usedEdges L').subtype (· ∈ I.graph.edgeSet) := by
        simp [he]
      rw [← h] at this
      simpa using this
  have hpath : ∀ i, L.path i = L'.path i := by
    intro i
    apply path_unique _ _ (L.simple i) (L'.simple i)
    intro x hx y hy
    have : s(x, y) ∈ usedEdges L := by
      rw [hU, usedEdges_mem]; exact ⟨i, hy⟩
    obtain ⟨j, hj⟩ := (usedEdges_mem L _).1 this
    have hxj := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hj
    by_cases hij : j = i
    · subst hij; exact hj
    · exact absurd hx (fun hx => L.disjoint j i hij hxj hx)
  cases L; cases L'
  simp only [Linkage.mk.injEq]
  funext i
  exact hpath i

end
end ShortestPlanarDisjoint.Main.Dev.I41
end

section
set_option autoImplicit false

namespace ShortestPlanarDisjoint.Main

open scoped Classical in
theorem chk_lemma_4_1 {n k : ℕ} (I : RoutingInput n k)
    (hk : 0 < k) (hplanar : RobertsonSeymour1986.GM5.IsPlanar I.graph)
    (hfeasible : Nonempty (Linkage I)) :
    1 - 1 / (n : ℚ) ≤ isolationProbability I := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact (I.terminal ⟨0, by omega⟩).elim0
    · exact h
  haveI : Finite (Linkage I) := Finite.of_injective _ Dev.I41.phi_inj
  haveI : Fintype (Linkage I) := Fintype.ofFinite _
  haveI : Nonempty (Linkage I) := hfeasible
  set R0 := I.randomRange with hR0
  set m := Fintype.card I.Edge with hm
  let c : I.Edge → ℕ := fun e => (I.edgeCount * n) ^ 2 * I.weight e.1 + 1
  have hcost : ∀ (R : Perturbation I) (L : Linkage I),
      L.costWith (perturbedWeight I R) = Dev.I41.W Dev.I41.phi c R L := by
    intro R L
    rw [Dev.I41.costWith_eq]
    unfold Dev.I41.W
    apply Finset.sum_congr rfl
    intro e _
    unfold perturbedWeight
    rw [dif_pos e.2]
    simp only [c]
    have : (⟨e.1, e.2⟩ : I.Edge) = e := rfl
    rw [this]
    ring
  have hset : (Finset.univ.filter (fun R : Perturbation I =>
      ∃! L : Linkage I, L.IsMinimumFor (perturbedWeight I R))) =
      Finset.univ.filter (fun R : Perturbation I => ∃! L : Linkage I, Dev.I41.IsMin Dev.I41.phi c R L) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : ∀ L : Linkage I, L.IsMinimumFor (perturbedWeight I R) ↔ Dev.I41.IsMin Dev.I41.phi c R L := by
      intro L
      unfold Linkage.IsMinimumFor Dev.I41.IsMin
      simp only [hcost]
    exact existsUnique_congr this
  have hiso := Dev.I41.isolation (Dev.I41.phi (I := I)) Dev.I41.phi_inj c R0
  have hcount : R0 ^ m ≤ m * R0 ^ (m - 1) + (Finset.univ.filter (fun R : Perturbation I =>
      ∃! L : Linkage I, L.IsMinimumFor (perturbedWeight I R))).card := by
    rw [hset]; exact hiso
  have hRge : m * n ≤ R0 := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (I.edgeCount * n)
    exact this
  have hRpos : 0 < R0 := by
    have : 0 < 2 ^ Nat.clog 2 (I.edgeCount * n) := by positivity
    exact this
  unfold isolationProbability
  rw [Fintype.card_fun, Fintype.card_fin]
  set cnt := (Finset.univ.filter (fun R : Perturbation I =>
      ∃! L : Linkage I, L.IsMinimumFor (perturbedWeight I R))).card with hcnt
  change 1 - 1 / (n : ℚ) ≤ (cnt : ℚ) / ((R0 ^ m : ℕ) : ℚ)
  push_cast
  have hNpos : (0 : ℚ) < (R0 : ℚ) ^ m := by positivity
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hNpos]
  have hcq : ((R0 : ℚ) ^ m) ≤ m * (R0 : ℚ) ^ (m - 1) + cnt := by exact_mod_cast hcount
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · rw [h0] at hcq ⊢
    have hinv : (0 : ℚ) ≤ 1 / (n : ℚ) := by positivity
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hcq ⊢
    linarith
  · have hpow : (R0 : ℚ) ^ m = R0 * (R0 : ℚ) ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hA : ((m : ℚ) * (R0 : ℚ) ^ (m - 1)) * n ≤ (R0 : ℚ) ^ m := by
      rw [hpow]
      have : (m : ℚ) * n ≤ R0 := by exact_mod_cast hRge
      have hp : (0 : ℚ) ≤ (R0 : ℚ) ^ (m - 1) := by positivity
      nlinarith
    have hB : (m : ℚ) * (R0 : ℚ) ^ (m - 1) ≤ (R0 : ℚ) ^ m / n := by
      rw [le_div_iff₀ hnq]; exact hA
    have : (1 - 1 / (n : ℚ)) * (R0 : ℚ) ^ m = (R0 : ℚ) ^ m - (R0 : ℚ) ^ m / n := by
      field_simp
    rw [this]
    linarith

end ShortestPlanarDisjoint.Main
end

theorem solution : type_of% @ShortestPlanarDisjoint.Main.chk_lemma_4_1 := @ShortestPlanarDisjoint.Main.chk_lemma_4_1
