-- Prove2me | solution 1 for RSGPaper.prop_2_3_vig_two_connected
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T01:08:36.553129+00:00
-- url     : https://prove2.me/submissions/5a34570f-3055-48c1-a3fa-16bdbb1b8261

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Theorems.hex_97.hex_80.Thm_RSGPaper_prop_2_2_vig_even_degree
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Prop23

open SimpleGraph

variable {V : Type} (G : SimpleGraph V)

/-- `a` and `b` are joined by a walk avoiding `x`. -/
def Av (x a b : V) : Prop := ∃ p : G.Walk a b, x ∉ p.support

variable {G}

lemma av_ne {x a b : V} (h : Av G x a b) : a ≠ x ∧ b ≠ x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun h => hp (h ▸ p.start_mem_support), fun h => hp (h ▸ p.end_mem_support)⟩

lemma av_refl {x a : V} (h : a ≠ x) : Av G x a a :=
  ⟨.nil, by simpa using h.symm⟩

lemma av_symm {x a b : V} (h : Av G x a b) : Av G x b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

lemma av_trans {x a b c : V} (h₁ : Av G x a b) (h₂ : Av G x b c) : Av G x a c := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, ?_⟩
  rw [Walk.mem_support_append_iff]
  rintro (h | h)
  · exact hp h
  · exact hq h

lemma av_adj {x a b : V} (ha : a ≠ x) (hb : b ≠ x) (h : G.Adj a b) : Av G x a b :=
  ⟨.cons h .nil, by simp [ha.symm, hb.symm]⟩

/-- The graph isomorphism underlying an automorphism. -/
def isoOf (f : GraphAut G) : G ≃g G := { f.val with map_rel_iff' := fun {u v} => f.property u v }

lemma av_map (f : GraphAut G) {x a b : V} (h : Av G x a b) :
    Av G (f.val x) (f.val a) (f.val b) := by
  obtain ⟨p, hp⟩ := h
  let q : G.Walk (f.val a) (f.val b) := p.map (isoOf f).toHom
  have hq : q.support = p.support.map (isoOf f).toHom := Walk.support_map _ _
  refine ⟨q, ?_⟩
  rw [hq, List.mem_map]
  rintro ⟨y, hy, hyx⟩
  have : y = x := f.val.injective hyx
  exact hp (this ▸ hy)

lemma reachable_map (f : GraphAut G) {a b : V} (h : G.Reachable a b) :
    G.Reachable (f.val a) (f.val b) :=
  h.map (isoOf f).toHom

/-- The last vertex before the first visit of `x` on a walk to `x`. -/
lemma last_before_aux {x : V} : ∀ {a b : V} (p : G.Walk a b), b = x → a ≠ x →
    ∃ u, Av G x a u ∧ G.Adj u x := by
  intro a b p
  induction p with
  | nil => intro hb ha; exact absurd hb ha
  | @cons a c _ hac q ih =>
    intro hb ha
    by_cases hc : c = x
    · subst hc
      exact ⟨a, av_refl ha, hac⟩
    · obtain ⟨u, hu, hux⟩ := ih hb hc
      exact ⟨u, av_trans (av_adj ha hc hac) hu, hux⟩

lemma last_before {x a : V} (p : G.Walk a x) (ha : a ≠ x) : ∃ u, Av G x a u ∧ G.Adj u x :=
  last_before_aux p rfl ha

/-- A walk from `a'` avoiding `x'` cannot meet a vertex `x` that is separated from `a'`
by `x'`. -/
lemma avoid_of_not {x x' a' y : V} (p : G.Walk a' y) (hp : x' ∉ p.support)
    (h : ¬ Av G x' a' x) : x ∉ p.support := by
  classical
  intro hx
  apply h
  refine ⟨p.takeUntil x hx, fun hx' => hp ?_⟩
  exact p.support_takeUntil_subset_support hx hx'

lemma av_avoid {x x' a' y : V} (h : ¬ Av G x' a' x) (hy : Av G x' a' y) :
    Av G x a' y := by
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, avoid_of_not p hp h⟩

variable [Finite V]

/-- In a VIG, no vertex separates two vertices of its own component. -/
lemma no_cut (hG : IsVIG G) (v : V) :
    ∀ x a b : V, G.Reachable v x → G.Reachable v a → G.Reachable v b → a ≠ x → b ≠ x →
      Av G x a b := by
  classical
  by_contra hcon
  push Not at hcon
  -- `A x a` is the piece containing `a` after deleting `x`
  let A : V → V → Set V := fun x a => {y | Av G x a y}
  have hex : ∃ n, ∃ x a b : V, G.Reachable v x ∧ G.Reachable v a ∧ G.Reachable v b ∧
      a ≠ x ∧ b ≠ x ∧ ¬ Av G x a b ∧ (A x a).ncard = n := by
    obtain ⟨x, a, b, hx, ha, hb, hax, hbx, hab⟩ := hcon
    exact ⟨_, x, a, b, hx, ha, hb, hax, hbx, hab, rfl⟩
  obtain ⟨x, a, b, hx, ha, hb, hax, hbx, hab, hn⟩ := Nat.find_spec hex
  -- a neighbour `u` of `x` in the piece of `a`
  obtain ⟨p⟩ : G.Reachable a x := ha.symm.trans hx
  obtain ⟨u, hau, hux⟩ := last_before p hax
  have hu_ne : u ≠ x := hux.ne
  obtain ⟨s, hss, -, hsu, hmove⟩ := hG u
  have hsx : s.val x ≠ x := hmove x hux
  have hus' : G.Adj u (s.val x) := by
    have := (s.property u x).mpr hux
    rwa [hsu] at this
  have hax' : Av G x a (s.val x) := av_trans hau (av_adj hu_ne hsx hus')
  have hss_apply : ∀ y, s.val (s.val y) = y := fun y => by
    have := congrArg (fun g : GraphAut G => g.val y) hss
    simpa using this
  have hvu : G.Reachable v u := ha.trans (let ⟨q, _⟩ := hau; q.reachable)
  have hC : ∀ y, G.Reachable v y → G.Reachable v (s.val y) := by
    intro y hy
    have h1 := reachable_map s (hvu.symm.trans hy)
    rw [hsu] at h1
    exact hvu.trans h1
  -- `s x` separates `s a` from `s b`
  have hab' : ¬ Av G (s.val x) (s.val a) (s.val b) := by
    intro h
    have := av_map s h
    rw [hss_apply, hss_apply, hss_apply] at this
    exact hab this
  have hsa_ne : s.val a ≠ s.val x := fun h => hax (s.val.injective h)
  have hsb_ne : s.val b ≠ s.val x := fun h => hbx (s.val.injective h)
  obtain ⟨a', ha'C, ha'ne, ha'x⟩ :
      ∃ a', G.Reachable v a' ∧ a' ≠ s.val x ∧ ¬ Av G (s.val x) a' x := by
    by_cases h1 : Av G (s.val x) (s.val a) x
    · exact ⟨s.val b, hC b hb, hsb_ne, fun h2 => hab' (av_trans h1 (av_symm h2))⟩
    · exact ⟨s.val a, hC a ha, hsa_ne, h1⟩
  have hnew : ∃ x₁ a₁ b₁ : V, G.Reachable v x₁ ∧ G.Reachable v a₁ ∧ G.Reachable v b₁ ∧
      a₁ ≠ x₁ ∧ b₁ ≠ x₁ ∧ ¬ Av G x₁ a₁ b₁ ∧ (A x₁ a₁).ncard = (A (s.val x) a').ncard :=
    ⟨s.val x, a', x, hC x hx, ha'C, hx, ha'ne, fun h => hsx h.symm, ha'x, rfl⟩
  have hmin := Nat.find_min' hex hnew
  -- `a'` lies in the piece of `a`
  obtain ⟨q⟩ : G.Reachable a' (s.val x) := ha'C.symm.trans (hC x hx)
  obtain ⟨w, ha'w, hwx'⟩ := last_before q ha'ne
  have ha'w_x : Av G x a' w := av_avoid ha'x ha'w
  have hwx : w ≠ x := (av_ne ha'w_x).2
  have haa' : Av G x a a' := av_trans hax' (av_symm (av_trans ha'w_x (av_adj hwx hsx hwx')))
  have hsub : A (s.val x) a' ⊂ A x a := by
    refine (Set.ssubset_iff_of_subset ?_).mpr ⟨s.val x, hax', ?_⟩
    · intro y hy
      exact av_trans haa' (av_avoid ha'x hy)
    · intro h
      exact (av_ne h).2 rfl
  have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
  omega

end RSGPaper.Prop23

open RSGPaper RSGPaper.Prop23 SimpleGraph in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (hG : IsVIG G) :
    ∀ v : V, (G.connectedComponentMk v).supp = {v} ∨
      (3 ≤ (G.connectedComponentMk v).supp.ncard ∧
        ∀ x ∈ (G.connectedComponentMk v).supp,
          (G.induce ((G.connectedComponentMk v).supp \ {x})).Connected) := by
  classical
  intro v
  have hsupp : (G.connectedComponentMk v).supp = {y | G.Reachable v y} := by
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
    exact reachable_comm
  rw [hsupp]
  by_cases hC : {y | G.Reachable v y} = ({v} : Set V)
  · exact Or.inl hC
  right
  have hw : ∃ w, G.Adj v w := by
    by_contra hno
    push Not at hno
    apply hC
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (hno _)
    · rintro rfl
      rfl
  obtain ⟨w, hvw⟩ := hw
  have heven := (prop_2_2_vig_even_degree G hG).1 v
  have hpos : 0 < (G.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hvw⟩
  have h2 : 1 < (G.neighborSet v).ncard := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨w1, w2, hw1, hw2, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
  have hw1' : G.Adj v w1 := hw1
  have hw2' : G.Adj v w2 := hw2
  refine ⟨?_, ?_⟩
  · have hsub : ({v, w1, w2} : Set V) ⊆ {y | G.Reachable v y} := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact hw1'.reachable
      · exact hw2'.reachable
    have h3 : ({v, w1, w2} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hne]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨G.ne_of_adj hw1', G.ne_of_adj hw2'⟩
    calc 3 = _ := h3.symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  · intro x hx
    rw [connected_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : G.Reachable v a ∧ a ≠ x := ⟨ha.1, fun h => ha.2 (Set.mem_singleton_iff.mpr h)⟩
      have hb' : G.Reachable v b ∧ b ≠ x := ⟨hb.1, fun h => hb.2 (Set.mem_singleton_iff.mpr h)⟩
      obtain ⟨p, hp⟩ := no_cut hG v x a b hx ha'.1 hb'.1 ha'.2 hb'.2
      have hsub : ∀ y ∈ p.support, y ∈ {y | G.Reachable v y} \ {x} := by
        intro y hy
        refine ⟨ha'.1.trans (p.takeUntil y hy).reachable, ?_⟩
        intro hyx
        rw [Set.mem_singleton_iff] at hyx
        exact hp (hyx ▸ hy)
      exact (p.induce _ hsub).reachable
    · by_cases hxv : x = v
      · subst hxv
        exact ⟨⟨w1, hw1'.reachable, fun h => G.ne_of_adj hw1' (Set.mem_singleton_iff.mp h).symm⟩⟩
      · exact ⟨⟨v, Reachable.refl v, fun h => hxv (Set.mem_singleton_iff.mp h).symm⟩⟩
