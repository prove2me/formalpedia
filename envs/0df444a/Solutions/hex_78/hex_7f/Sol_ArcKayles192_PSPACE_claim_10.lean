-- Prove2me | solution 1 for ArcKayles192.PSPACE.claim_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:11.359252+00:00
-- url     : https://prove2.me/submissions/1129d7e6-3e2f-4605-9a08-61eb3ae925f2

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_15.hex_3a.Def_ArcKayles192_PSPACE_Construction
import Theorems.hex_8d.hex_51.Thm_ArcKayles192_PSPACE_lemma_3
import Theorems.hex_20.hex_89.Thm_ArcKayles192_PSPACE_lemma_6

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

section Game
variable {V : Type*} [DecidableEq V]

def remove (S : Finset V) (u v : V) : Finset V := S \ {u, v}

@[simp] theorem remove_mem (S : Finset V) (u v w : V) :
    w ∈ remove S u v ↔ w ≠ v ∧ w ≠ u ∧ w ∈ S := by
  simp only [remove, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem remove_subset (S : Finset V) (u v : V) : remove S u v ⊆ S := Finset.sdiff_subset

theorem remove_swap (S : Finset V) (u w : V) : remove S u w = remove S w u := by
  simp [remove, Finset.pair_comm]

theorem remove_card_lt (S : Finset V) {u : V} (v : V) (hu : u ∈ S) :
    (remove S u v).card < S.card := card_sdiff_pair_lt v hu

theorem winning_iff_move (G : SimpleGraph V) (S : Finset V) :
    FirstPlayerWins G S ↔ ∃ u ∈ S, ∃ w ∈ S, G.Adj u w ∧ ¬ FirstPlayerWins G (remove S u w) := by
  rw [FirstPlayerWins]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, ha⟩, h⟩
    exact ⟨u, hu, v, hv, ha, h⟩
  · rintro ⟨u, hu, v, hv, ha, h⟩
    exact ⟨u, v, ⟨hu, hv, ha⟩, h⟩

theorem losing_iff_zero (G : SimpleGraph V) (S : Finset V) :
    ¬ FirstPlayerWins G S ↔ sg G S = 0 := lemma_3 G S

lemma sg_eq' (G : SimpleGraph V) (S : Finset V) :
    sg G S = mex {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x} := by
  rw [sg]

lemma opt_finite (G : SimpleGraph V) (S : Finset V) :
    {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}.Finite := by
  apply Set.Finite.subset ((S ×ˢ S).finite_toSet.image (fun p : V × V => sg G (S \ {p.1, p.2})))
  rintro x ⟨u, v, ⟨hu, hv, _⟩, rfl⟩
  exact ⟨(u, v), by simp [hu, hv], rfl⟩

lemma sg_char (G : SimpleGraph V) (S : Finset V) :
    (∀ i < sg G S, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ sg G (remove S u v) = i) ∧
    (∀ u v, u ∈ S → v ∈ S → G.Adj u v → sg G (remove S u v) ≠ sg G S) := by
  have hne : ({x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ).Nonempty :=
    (opt_finite G S).infinite_compl.nonempty
  have hmex : sg G S =
      sInf {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
    rw [sg_eq']; rfl
  constructor
  · intro i hi
    rw [hmex] at hi
    by_contra hcon
    have hmem : i ∈ {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
      intro ⟨u, v, ⟨hu, hv, ha⟩, h⟩
      exact hcon ⟨u, hu, v, hv, ha, h⟩
    exact absurd (Nat.sInf_le hmem) (by omega)
  · intro u v hu hv ha h
    have hmem : sg G S ∈
        {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
      rw [hmex]; exact Nat.sInf_mem hne
    exact hmem ⟨u, v, ⟨hu, hv, ha⟩, h⟩

lemma sg_eq_of (G : SimpleGraph V) (S : Finset V) (x : ℕ)
    (h1 : ∀ i < x, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ sg G (remove S u v) = i)
    (h2 : ∀ u v, u ∈ S → v ∈ S → G.Adj u v → sg G (remove S u v) ≠ x) : sg G S = x := by
  obtain ⟨c1, c2⟩ := sg_char G S
  rcases lt_trichotomy (sg G S) x with h | h | h
  · obtain ⟨u, hu, v, hv, ha, he⟩ := h1 _ h
    exact absurd he (c2 u v hu hv ha)
  · exact h
  · obtain ⟨u, hu, v, hv, ha, he⟩ := c1 _ h
    exact absurd he (h2 u v hu hv ha)

theorem remove_union_left (S T : Finset V)
    (hd : Disjoint S T) (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
    remove (S ∪ T) u v = remove S u v ∪ T := by
  have huT : u ∉ T := Finset.disjoint_left.mp hd hu
  have hvT : v ∉ T := Finset.disjoint_left.mp hd hv
  ext x
  simp only [remove_mem, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr h3
  · rintro (⟨h1, h2, h3⟩ | h3)
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨fun h => hvT (h ▸ h3), fun h => huT (h ▸ h3), Or.inr h3⟩

theorem disjoint_union (G : SimpleGraph V)
    (S T : Finset V) (hd : Disjoint S T)
    (hn : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    sg G (S ∪ T) = (sg G S) ^^^ (sg G T) := by
  induction hsize : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    have leftChild (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
        sg G (remove (S ∪ T) u v) = (sg G (remove S u v)) ^^^ (sg G T) := by
      rw [remove_union_left S T hd u v hu hv]
      apply ih ((remove S u v).card + T.card)
      · have hlt : (remove S u v).card < S.card := remove_card_lt S v hu
        omega
      · exact hd.mono_left (remove_subset S u v)
      · intro x hx y hy
        exact hn x (remove_subset S u v hx) y hy
      · rfl
    have rightChild (u v : V) (hu : u ∈ T) (hv : v ∈ T) :
        sg G (remove (S ∪ T) u v) = (sg G S) ^^^ (sg G (remove T u v)) := by
      rw [Finset.union_comm S T, remove_union_left T S hd.symm u v hu hv,
        Finset.union_comm (remove T u v) S]
      apply ih (S.card + (remove T u v).card)
      · have hlt : (remove T u v).card < T.card := remove_card_lt T v hu
        omega
      · exact hd.mono_right (remove_subset T u v)
      · intro x hx y hy
        exact hn x hx y (remove_subset T u v hy)
      · rfl
    have cases (u v : V) (hu : u ∈ S ∪ T) (hv : v ∈ S ∪ T) (he : G.Adj u v) :
        (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl ⟨hu, hv⟩
      · exact absurd he (hn u hu v hv)
      · exact absurd he.symm (hn v hv u hu)
      · exact Or.inr ⟨hu, hv⟩
    apply sg_eq_of
    · intro i hi
      rcases Nat.lt_xor_cases hi with hleft | hright
      · obtain ⟨u, hu, v, hv, he, hh⟩ := (sg_char G S).1 _ hleft
        refine ⟨u, Finset.mem_union_left T hu, v, Finset.mem_union_left T hv, he, ?_⟩
        rw [leftChild u v hu hv, hh]
        exact Nat.xor_xor_cancel_right _ _
      · obtain ⟨u, hu, v, hv, he, hh⟩ := (sg_char G T).1 _ hright
        refine ⟨u, Finset.mem_union_right S hu, v, Finset.mem_union_right S hv, he, ?_⟩
        rw [rightChild u v hu hv, hh]
        rw [Nat.xor_comm (sg G S), Nat.xor_xor_cancel_right]
    · intro u v hu hv he hh
      rcases cases u v hu hv he with ⟨huS, hvS⟩ | ⟨huT, hvT⟩
      · rw [leftChild u v huS hvS] at hh
        have hc := congrArg (fun x => x ^^^ (sg G T)) hh
        simp only [Nat.xor_xor_cancel_right] at hc
        exact (sg_char G S).2 u v huS hvS he hc
      · rw [rightChild u v huT hvT] at hh
        have hc := congrArg (fun x => (sg G S) ^^^ x) hh
        simp only [Nat.xor_xor_cancel_left] at hc
        exact (sg_char G T).2 u v huT hvT he hc

structure Partition (G : SimpleGraph V) (S L R I : Finset V) : Prop where
  cover : S = L ∪ R ∪ I
  left_right : Disjoint L R
  left_independent : Disjoint L I
  right_independent : Disjoint R I
  left_stable : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v
  right_stable : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v
  independent_stable : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  complete : ∀ u ∈ L, ∀ v ∈ R, G.Adj u v
  pendant : ∀ u ∈ L ∪ R, ∃ v ∈ I, G.Adj u v ∧ ∀ w ∈ S, G.Adj v w → w = u

theorem value_eq (G : SimpleGraph V) (S L R I : Finset V) (h : Partition G S L R I) :
    sg G S = g L.card R.card := by
  apply lemma_6 G S L R I h.cover.symm
  · exact Finset.disjoint_union_left.mpr ⟨h.left_independent, h.right_independent⟩
  · intro u hu w hw
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hw with hw | hw
    · have hwR : w ∉ R := Finset.disjoint_left.mp h.left_right hw
      exact ⟨fun ha => absurd ha (h.left_stable u hu w hw), fun hh => absurd (hh.mp hu) hwR⟩
    · exact ⟨fun _ => ⟨fun _ => hw, fun _ => hu⟩, fun _ => h.complete u hu w hw⟩
    · have huL : u ∉ L := Finset.disjoint_right.mp h.left_right hu
      have hwR : w ∉ R := Finset.disjoint_left.mp h.left_right hw
      exact ⟨fun _ => ⟨fun hh => absurd hh huL, fun hh => absurd hh hwR⟩,
        fun _ => (h.complete w hw u hu).symm⟩
    · have huL : u ∉ L := Finset.disjoint_right.mp h.left_right hu
      exact ⟨fun ha => absurd ha (h.right_stable u hu w hw), fun hh => absurd (hh.mpr hw) huL⟩
  · exact h.independent_stable
  · exact h.pendant

theorem winning_of_value_ne_zero (G : SimpleGraph V) (S : Finset V) (h : sg G S ≠ 0) :
    FirstPlayerWins G S := by
  by_contra hn
  exact h ((losing_iff_zero G S).mp hn)

theorem winning_of_zero_reply (G : SimpleGraph V)
    (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (he : G.Adj u v)
    (hz : sg G (remove S u v) = 0) : FirstPlayerWins G S :=
  (winning_iff_move G S).mpr ⟨u, hu, v, hv, he, (losing_iff_zero G _).mpr hz⟩

end Game

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

abbrev Vertex (φ : PosCNF) := Vtx φ.n φ.m

def vertexEdge (φ : PosCNF) (x w : Vertex φ) : Prop :=
  (x = .s ∧ w = .t) ∨
  (∃ j, x = .s ∧ w = .a j) ∨
  (∃ j, x = .a j ∧ w = .b j) ∨
  (∃ j i, x = .b j ∧ w = .v i) ∨
  (∃ i, x = .v i ∧ w = .ti i) ∨
  (∃ i : Fin φ.n, x = .v (vIdx φ.m i) ∧ w = .f i) ∨
  (∃ j : Fin φ.m, ∃ i ∈ φ.clause j, x = .b j ∧ w = .f i) ∨
  (∃ i, x = .s ∧ w = .y i) ∨
  (∃ i, x = .y i ∧ w = .z i)

theorem edgeRel_iff {φ : PosCNF} (x w : Vertex φ) : edgeRel φ x w ↔ vertexEdge φ x w := by
  cases x <;> cases w <;> simp [edgeRel, vertexEdge, eq_comm]

theorem gphi_adj {φ : PosCNF} (x w : Vertex φ) :
    (Gphi φ).Adj x w ↔ x ≠ w ∧ (vertexEdge φ x w ∨ vertexEdge φ w x) := by
  simp only [Gphi, SimpleGraph.fromRel_adj, edgeRel_iff]

theorem adj_s {φ : PosCNF} (w : Vertex φ) :
    (Gphi φ).Adj .s w ↔ w = .t ∨ (∃ j, w = .a j) ∨ (∃ i, w = .y i) := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_t {φ : PosCNF} (w : Vertex φ) :
    (Gphi φ).Adj .t w ↔ w = .s := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_a {φ : PosCNF} (j : Fin φ.m) (w : Vertex φ) :
    (Gphi φ).Adj (.a j) w ↔ w = .s ∨ w = .b j := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_b {φ : PosCNF} (j : Fin φ.m) (w : Vertex φ) :
    (Gphi φ).Adj (.b j) w ↔ w = .a j ∨ (∃ i, w = .v i) ∨ (∃ i ∈ φ.clause j, w = .f i) := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_vt {φ : PosCNF} (i : Fin (Rc φ.n φ.m)) (w : Vertex φ) :
    (Gphi φ).Adj (.ti i) w ↔ w = .v i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_y {φ : PosCNF} (i : Fin (Kc φ.n)) (w : Vertex φ) :
    (Gphi φ).Adj (.y i) w ↔ w = .s ∨ w = .z i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_z {φ : PosCNF} (i : Fin (Kc φ.n)) (w : Vertex φ) :
    (Gphi φ).Adj (.z i) w ↔ w = .y i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

def sameVertexEdge {φ : PosCNF} (x w u v : Vertex φ) : Prop :=
  (x = u ∧ w = v) ∨ (x = v ∧ w = u)

def vertexRegular {φ : PosCNF} (x w : Vertex φ) : Prop :=
  (∃ i, sameVertexEdge x w (.v i) (.ti i)) ∨
  (∃ i, sameVertexEdge x w (.v (vIdx φ.m i)) (.f i)) ∨
  (∃ i, sameVertexEdge x w (.y i) (.z i))

theorem regular_iff {φ : PosCNF} (x w : Vertex φ) :
    vertexRegular x w ↔ IsAssignMove φ x w ∨ IsPassMove φ x w := by
  simp only [vertexRegular, sameVertexEdge, IsAssignMove, IsPassMove, Sym2.eq_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · by_cases hin : i.val < φ.n
      · left
        refine ⟨⟨i.val, hin⟩, Or.inl ?_⟩
        have : vIdx φ.m (⟨i.val, hin⟩ : Fin φ.n) = i := Fin.ext rfl
        rw [this]; exact hi
      · right; left
        exact ⟨i, by omega, hi⟩
    · left; exact ⟨i, Or.inr hi⟩
    · right; right; exact ⟨i, hi⟩
  · rintro (⟨i, hi | hi⟩ | ⟨i, _, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨vIdx φ.m i, hi⟩
    · exact Or.inr (Or.inl ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr (Or.inr ⟨i, hi⟩)

abbrev VertexReachable (φ : PosCNF) := ReachableByAP φ

theorem VertexReachable.step' {φ : PosCNF} {S : Finset (Vertex φ)} {u w : Vertex φ}
    (h : VertexReachable φ S) (hu : u ∈ S) (hw : w ∈ S) (he : (Gphi φ).Adj u w)
    (hr : vertexRegular u w) : VertexReachable φ (remove S u w) :=
  ReachableByAP.step h hu hw he ((regular_iff u w).mp hr)

theorem reach_ind {φ : PosCNF} {P : Finset (Vertex φ) → Prop}
    (h0 : P Finset.univ)
    (hstep : ∀ S u w, VertexReachable φ S → P S → u ∈ S → w ∈ S → (Gphi φ).Adj u w →
      vertexRegular u w → P (remove S u w))
    {S : Finset (Vertex φ)} (hS : VertexReachable φ S) : P S := by
  induction hS with
  | start => exact h0
  | step h hu hw he hr ih => exact hstep _ _ _ h ih hu hw he ((regular_iff _ _).mpr hr)

structure RegularInvariant {φ : PosCNF} (S : Finset (Vertex φ)) : Prop where
  s_mem : Vtx.s ∈ S
  t_mem : Vtx.t ∈ S
  a_mem : ∀ j, Vtx.a j ∈ S
  b_mem : ∀ j, Vtx.b j ∈ S
  vt_mem : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S
  yz_mem : ∀ i, Vtx.y i ∈ S ↔ Vtx.z i ∈ S

theorem regular_invariant {φ : PosCNF} (S : Finset (Vertex φ))
    (h : VertexReachable φ S) : RegularInvariant S := by
  refine reach_ind ?_ ?_ h
  · constructor <;> simp
  · intro S u w _ ih _ _ _ hr
    rcases hr with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      constructor
      · simpa using ih.s_mem
      · simpa using ih.t_mem
      · intro j; simpa using ih.a_mem j
      · intro j; simpa using ih.b_mem j
      · intro j hj
        simp only [remove_mem] at hj ⊢
        have hm := ih.vt_mem j hj.2.2
        simp_all
      · intro j
        simp only [remove_mem]
        have hm := ih.yz_mem j
        simp_all

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

def isTail {φ : PosCNF} : Vertex φ → Bool
  | .y _ | .z _ => true
  | _ => false

def core {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) :=
  S.filter fun x => isTail x = false

def tail {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) :=
  S.filter fun x => isTail x = true

def liveV {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Rc φ.n φ.m)) :=
  Finset.univ.filter fun i => Vtx.v i ∈ S

def liveY {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Kc φ.n)) :=
  Finset.univ.filter fun i => Vtx.y i ∈ S

def liveB {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin φ.m) :=
  Finset.univ.filter fun j => Vtx.b j ∈ S

def liveZ {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Kc φ.n)) :=
  Finset.univ.filter fun i => Vtx.z i ∈ S

def coreB {φ : PosCNF} (Q : Finset (Fin φ.m)) : Finset (Vertex φ) := Q.image Vtx.b

def coreV {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) := (liveV S).image Vtx.v

def coreSel {φ : PosCNF} (Q : Finset (Fin φ.m)) : Vertex φ → Bool
  | .t | .a _ | .ti _ | .f _ => true
  | .b j => decide (j ∉ Q)
  | _ => false

def coreI {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m)) :
    Finset (Vertex φ) := S.filter fun x => coreSel Q x = true

theorem rCount_eq {φ : PosCNF} (S : Finset (Vertex φ)) : rCount S = (liveV S).card := by
  have : S ∩ classV φ.n φ.m = (liveV S).image Vtx.v := by
    ext x; cases x <;> simp [classV, liveV]
  rw [rCount, this, Finset.card_image_of_injective _ (fun _ _ h => Vtx.v.inj h)]

theorem kCount_eq {φ : PosCNF} (S : Finset (Vertex φ)) : kCount S = (liveY S).card := by
  have : S ∩ classY φ.n φ.m = (liveY S).image Vtx.y := by
    ext x; cases x <;> simp [classY, liveY]
  rw [kCount, this, Finset.card_image_of_injective _ (fun _ _ h => Vtx.y.inj h)]

theorem core_partition {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m))
    (hs : Vtx.s ∉ S)
    (hQ : ∀ j ∈ Q, Vtx.b j ∈ S ∧ Vtx.a j ∈ S)
    (hv : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S)
    (ho : ∀ j, Vtx.b j ∈ S → j ∉ Q →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    Partition (Gphi φ) (core S) (coreB Q) (coreV S) (coreI S Q) := by
  constructor
  · ext x
    simp only [core, coreB, coreV, coreI, liveV, Finset.mem_union,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    cases x <;> simp [isTail, coreSel, hs]
    case b j =>
      by_cases hj : j ∈ Q
      · simp [hj, (hQ j hj).1]
      · simp [hj]
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp [coreV] at hx'
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp [coreI, coreSel, hj] at hx'
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simp [coreI, coreSel] at hx'
  · intro x hx w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    simp [adj_b]
  · intro x hx w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    simp [gphi_adj, vertexEdge]
  · intro x hx w hw he
    simp only [coreI, Finset.mem_filter] at hx hw
    clear hQ hv hs
    cases x <;> simp [coreSel] at hx
    all_goals cases w <;> simp [coreSel] at hw
    all_goals simp [gphi_adj, vertexEdge] at he
    all_goals first
      | exact (ho _ hx.1 hx.2).2 _ he hw
      | exact (ho _ hw.1 hw.2).2 _ he hx
      | exact (ho _ hx.1 hx.2).1 (he ▸ hw.1)
      | exact (ho _ hw.1 hw.2).1 (he ▸ hx.1)
      | (subst he; exact (ho _ hx.1 hx.2).1 hw.1)
      | (subst he; exact (ho _ hw.1 hw.2).1 hx.1)
      | (subst he; exact (ho _ hw.1 hw.2).1 hx)
      | (subst he; exact (ho _ hx.1 hx.2).1 hw)
  · intro x hx w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    simp [adj_b]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨.a j, ?_, ?_, ?_⟩
      · simp [coreI, coreSel, (hQ j hj).2]
      · exact ((adj_a j (.b j)).mpr (Or.inr rfl)).symm
      · intro w hw he
        rcases (adj_a j w).mp he with rfl | h
        · exact False.elim (hs (Finset.mem_filter.mp hw).1)
        · exact h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiS : Vtx.v i ∈ S := (Finset.mem_filter.mp hi).2
      refine ⟨.ti i, ?_, ?_, ?_⟩
      · simp [coreI, coreSel, hv i hiS]
      · exact ((adj_vt i (.v i)).mpr rfl).symm
      · intro w _ he
        exact (adj_vt i w).mp he

theorem core_value {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m))
    (hs : Vtx.s ∉ S)
    (hQ : ∀ j ∈ Q, Vtx.b j ∈ S ∧ Vtx.a j ∈ S)
    (hv : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S)
    (ho : ∀ j, Vtx.b j ∈ S → j ∉ Q →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    sg (Gphi φ) (core S) = g Q.card (liveV S).card := by
  have h := value_eq (Gphi φ) _ _ _ _ (core_partition S Q hs hQ hv ho)
  simpa only [coreB, coreV,
    Finset.card_image_of_injective Q (fun _ _ h => Vtx.b.inj h),
    Finset.card_image_of_injective (liveV S) (fun _ _ h => Vtx.v.inj h)] using h

theorem tail_value_of_protected {φ : PosCNF} (S : Finset (Vertex φ))
    (hp : ∀ i, Vtx.y i ∈ S → Vtx.z i ∈ S) :
    sg (Gphi φ) (tail S) = (liveY S).card % 2 := by
  have hpart : Partition (Gphi φ) (tail S)
      ((liveY S).image Vtx.y) ∅ ((liveZ S).image Vtx.z) := by
    constructor
    · ext x
      simp only [tail, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      cases x <;> simp [isTail, liveY, liveZ]
    · simp
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simp at hx'
    · simp
    · intro x hx w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      simp [adj_y]
    · simp
    · intro x hx w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      simp [adj_z]
    · simp
    · intro x hx
      simp only [Finset.union_empty] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiS : Vtx.y i ∈ S := (Finset.mem_filter.mp hi).2
      refine ⟨.z i, ?_, (adj_y i (.z i)).mpr (Or.inr rfl), ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hiS⟩)
      · intro w _ he
        exact (adj_z i w).mp he
  have h := value_eq (Gphi φ) _ _ _ _ hpart
  simpa [g, Finset.card_image_of_injective (liveY S) (fun _ _ h => Vtx.y.inj h)] using h

theorem core_tail_union {φ : PosCNF} (S : Finset (Vertex φ)) : core S ∪ tail S = S := by
  ext x
  simp only [core, tail, Finset.mem_union, Finset.mem_filter]
  cases isTail x <;> simp

theorem split_value {φ : PosCNF} (S : Finset (Vertex φ)) (hs : Vtx.s ∉ S) :
    sg (Gphi φ) S = (sg (Gphi φ) (core S)) ^^^ (sg (Gphi φ) (tail S)) := by
  conv_lhs => rw [← core_tail_union S]
  apply disjoint_union
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx').2
    rw [h1] at h2; exact Bool.false_ne_true h2
  · intro x hx w hw he
    simp only [core, tail, Finset.mem_filter] at hx hw
    cases x <;> cases w <;> simp_all [isTail, gphi_adj, vertexEdge]

structure Protected {φ : PosCNF} (S : Finset (Vertex φ)) : Prop where
  clause : ∀ j, Vtx.b j ∈ S → Vtx.a j ∈ S
  varLeaf : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S
  pass : ∀ i, Vtx.y i ∈ S → Vtx.z i ∈ S

theorem regular_protected {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S) :
    Protected S := ⟨fun j _ => h.a_mem j, h.vt_mem, fun i => (h.yz_mem i).mp⟩

theorem protects_remove {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (u w : Vertex φ)
    (ha : ∀ j, Vtx.a j = u ∨ Vtx.a j = w → Vtx.b j = u ∨ Vtx.b j = w)
    (ht : ∀ i, Vtx.ti i = u ∨ Vtx.ti i = w → Vtx.v i = u ∨ Vtx.v i = w)
    (hz : ∀ i, Vtx.z i = u ∨ Vtx.z i = w → Vtx.y i = u ∨ Vtx.y i = w) :
    Protected (remove S u w) := by
  have keep {J : Type} (node leaf : J → Vertex φ)
      (hkeep : ∀ i, node i ∈ S → leaf i ∈ S)
      (hdel : ∀ i, leaf i = u ∨ leaf i = w → node i = u ∨ node i = w) :
      ∀ i, node i ∈ remove S u w → leaf i ∈ remove S u w := by
    intro i hi
    obtain ⟨hiw, hiu, hiS⟩ := (remove_mem S u w _).mp hi
    apply (remove_mem S u w _).mpr
    refine ⟨?_, ?_, hkeep i hiS⟩
    · intro he
      rcases hdel i (Or.inr he) with he' | he'
      · exact hiu he'
      · exact hiw he'
    · intro he
      rcases hdel i (Or.inl he) with he' | he'
      · exact hiu he'
      · exact hiw he'
  exact ⟨keep Vtx.b Vtx.a h.clause ha, keep Vtx.v Vtx.ti h.varLeaf ht,
    keep Vtx.y Vtx.z h.pass hz⟩

theorem protected_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hs : Vtx.s ∉ S) :
    sg (Gphi φ) S = (g (liveB S).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  have hQ : ∀ j ∈ liveB S, Vtx.b j ∈ S ∧ Vtx.a j ∈ S := by
    intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    exact ⟨hb, h.clause j hb⟩
  have ho : ∀ j, Vtx.b j ∈ S → j ∉ liveB S →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S := by
    intro j hj hn
    exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  rw [split_value S hs, core_value S (liveB S) hs hQ h.varLeaf ho,
    tail_value_of_protected S h.pass]

theorem central_t_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S) :
    sg (Gphi φ) (remove S .s .t) =
      (g (liveB S).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  have hp : Protected (remove S .s .t) := by
    apply protects_remove S h <;> simp
  have hs : Vtx.s ∉ remove S .s .t := by simp
  have hb : liveB (remove S .s .t) = liveB S := by ext j; simp [liveB]
  have hv : liveV (remove S .s .t) = liveV S := by ext j; simp [liveV]
  have hy : liveY (remove S .s .t) = liveY S := by ext j; simp [liveY]
  rw [protected_value _ hp hs, hb, hv, hy]

theorem central_y_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (i : Fin (Kc φ.n)) :
    sg (Gphi φ) (remove S .s (.y i)) =
      (g (liveB S).card (liveV S).card) ^^^ (((liveY S).erase i).card % 2) := by
  have hp : Protected (remove S .s (.y i)) := by
    apply protects_remove S h <;> simp
  have hs : Vtx.s ∉ remove S .s (.y i) := by simp
  have hb : liveB (remove S .s (.y i)) = liveB S := by ext j; simp [liveB]
  have hv : liveV (remove S .s (.y i)) = liveV S := by ext j; simp [liveV]
  have hy : liveY (remove S .s (.y i)) = (liveY S).erase i := by
    ext j; simp [liveY] <;> tauto
  rw [protected_value _ hp hs, hb, hv, hy]

theorem parity_xor (r k : ℕ) : (r % 2) ^^^ (k % 2) = (r + k) % 2 := by
  rw [Nat.add_mod]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hk with hk | hk <;> rw [hr, hk] <;> decide

theorem exceptional_value {φ : PosCNF} (A : Finset (Vertex φ)) (hA : RegularInvariant A)
    (j : Fin φ.m) (hj : ∀ i ∈ φ.clause j, Vtx.f i ∉ A)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV A).card) :
    sg (Gphi φ) (remove A .s (.a j)) = ((liveV A).card + (liveY A).card) % 2 := by
  let D := remove A Vtx.s (Vtx.a j)
  let Q : Finset (Fin φ.m) := Finset.univ.erase j
  have hs : Vtx.s ∉ D := by simp [D]
  have hQ : ∀ q ∈ Q, Vtx.b q ∈ D ∧ Vtx.a q ∈ D := by
    intro q hq
    have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
    simp [D, hA.b_mem q, hA.a_mem q, hqj]
  have hv : ∀ i, Vtx.v i ∈ D → Vtx.ti i ∈ D := by
    intro i hi
    have hiA := remove_subset A Vtx.s (Vtx.a j) hi
    simp [D, hA.vt_mem i hiA]
  have ho : ∀ q, Vtx.b q ∈ D → q ∉ Q →
      Vtx.a q ∉ D ∧ ∀ i ∈ φ.clause q, Vtx.f i ∉ D := by
    intro q _ hq
    have hqj : q = j := by simpa [Q] using hq
    subst q
    constructor
    · simp [D]
    · intro i hi hmem
      exact hj i hi (remove_subset A Vtx.s (Vtx.a j) hmem)
  have hp : ∀ i, Vtx.y i ∈ D → Vtx.z i ∈ D := by
    intro i hi
    have hiA := remove_subset A Vtx.s (Vtx.a j) hi
    simp [D, (hA.yz_mem i).mp hiA]
  have hvset : liveV D = liveV A := by ext i; simp [liveV, D]
  have hyset : liveY D = liveY A := by ext i; simp [liveY, D]
  have hc := core_value D Q hs hQ hv ho
  have ht := tail_value_of_protected D hp
  have hqc : Q.card = φ.m - 1 := by simp [Q]
  have hg : g (φ.m - 1) (liveV A).card = (liveV A).card % 2 := by
    unfold g
    omega
  change sg (Gphi φ) D = _
  rw [split_value D hs, hc, ht, hqc, hvset, hyset, hg, parity_xor]

theorem high_xor_nonzero (a k : ℕ) (ha : a = 2 ∨ a = 3) : a ^^^ (k % 2) ≠ 0 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hk with hk | hk <;> rw [hk] <;> decide

theorem central_t_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hmin : min (liveB S).card (liveV S).card % 2 = 1) :
    FirstPlayerWins (Gphi φ) (remove S .s .t) := by
  apply winning_of_value_ne_zero
  rw [central_t_value S h]
  apply high_xor_nonzero
  unfold g
  omega

theorem central_y_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (i : Fin (Kc φ.n))
    (hmin : min (liveB S).card (liveV S).card % 2 = 1) :
    FirstPlayerWins (Gphi φ) (remove S .s (.y i)) := by
  apply winning_of_value_ne_zero
  rw [central_y_value S h i]
  apply high_xor_nonzero
  unfold g
  omega

theorem central_reply_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hs : Vtx.s ∈ S) (ht : Vtx.t ∈ S) (hk : 0 < (liveY S).card)
    (hmin : min (liveB S).card (liveV S).card % 2 = 0) :
    FirstPlayerWins (Gphi φ) S := by
  have hg : g (liveB S).card (liveV S).card =
      ((liveB S).card + (liveV S).card) % 2 := by simp [g, hmin]
  by_cases hz : ((liveB S).card + (liveV S).card + (liveY S).card) % 2 = 0
  · apply winning_of_zero_reply (Gphi φ) S .s .t hs ht
      ((adj_s (.t : Vertex φ)).mpr (Or.inl rfl))
    rw [central_t_value S h, hg, parity_xor]
    exact hz
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
    have hiS : Vtx.y i ∈ S := (Finset.mem_filter.mp hi).2
    apply winning_of_zero_reply (Gphi φ) S .s (.y i) hs hiS
      ((adj_s (.y i)).mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
    rw [central_y_value S h i, Finset.card_erase_of_mem hi, hg, parity_xor]
    omega

theorem liveV_remove_b_lower {φ : PosCNF} (S : Finset (Vertex φ))
    (j : Fin φ.m) (x : Vertex φ) :
    (liveV S).card - 1 ≤ (liveV (remove S (.b j) x)).card := by
  have hcases : liveV (remove S (.b j) x) = liveV S ∨
      ∃ i, liveV (remove S (.b j) x) = (liveV S).erase i := by
    cases x
    case v i =>
      right
      refine ⟨i, ?_⟩
      ext q; simp [liveV] <;> tauto
    all_goals left; ext i; simp [liveV]
  rcases hcases with h | ⟨i, h⟩
  · rw [h]; omega
  · rw [h]; exact Finset.pred_card_le_card_erase

theorem protected_remove_b {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (x : Vertex φ) (he : (Gphi φ).Adj (.b j) x) :
    Protected (remove S (.b j) x) := by
  rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩
  all_goals apply protects_remove S h <;> simp

theorem clause_deviation_winning {φ : PosCNF} (S : Finset (Vertex φ))
    (h : RegularInvariant S) (hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card) (hk : 0 < (liveY S).card)
    (j : Fin φ.m) (x : Vertex φ) (he : (Gphi φ).Adj (.b j) x) :
    FirstPlayerWins (Gphi φ) (remove S (.b j) x) := by
  have hp := protected_remove_b S (regular_protected S h) j x he
  have hlow := liveV_remove_b_lower S j x
  have hs : Vtx.s ∈ remove S (.b j) x := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      simpa using h.s_mem
  have ht : Vtx.t ∈ remove S (.b j) x := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      simpa using h.t_mem
  have hb : liveB (remove S (.b j) x) = Finset.univ.erase j := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      (ext q; simp [liveB, h.b_mem])
  have hy : liveY (remove S (.b j) x) = liveY S := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      (ext q; simp [liveY])
  apply central_reply_wins _ hp hs ht
  · rwa [hy]
  · rw [hb]
    have hcard : (Finset.univ.erase j).card = φ.m - 1 := by simp
    rw [hcard]
    omega

theorem remove_remove_comm {φ : PosCNF} (S : Finset (Vertex φ)) (a b c d : Vertex φ) :
    remove (remove S a b) c d = remove (remove S b c) a d := by
  ext x; simp only [remove_mem] <;> tauto

theorem clause_reply_f_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (i : Fin φ.n) :
    sg (Gphi φ) (remove (remove S .s (.a j)) (.b j) (.f i)) =
      (g ((liveB S).erase j).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  let D := remove (remove S Vtx.s (Vtx.a j)) (Vtx.b j) (Vtx.f i)
  have horder : D = remove (remove S (.a j) (.b j)) .s (.f i) := remove_remove_comm _ _ _ _ _
  have hp : Protected D := by
    rw [horder]
    have hbase : Protected (remove S (.a j) (.b j)) := by
      apply protects_remove S h <;> simp
    apply protects_remove _ hbase <;> simp
  have hs : Vtx.s ∉ D := by simp [D]
  have hb : liveB D = (liveB S).erase j := by ext q; simp [liveB, D] <;> tauto
  have hv : liveV D = liveV S := by ext q; simp [liveV, D]
  have hy : liveY D = liveY S := by ext q; simp [liveY, D]
  change sg (Gphi φ) D = _
  rw [protected_value _ hp hs, hb, hv, hy]

theorem clause_reply_v_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    sg (Gphi φ) (remove (remove S .s (.a j)) (.b j) (.v i)) =
      (g ((liveB S).erase j).card ((liveV S).erase i).card) ^^^ ((liveY S).card % 2) := by
  let D := remove (remove S Vtx.s (Vtx.a j)) (Vtx.b j) (Vtx.v i)
  have horder : D = remove (remove S (.a j) (.b j)) .s (.v i) := remove_remove_comm _ _ _ _ _
  have hp : Protected D := by
    rw [horder]
    have hbase : Protected (remove S (.a j) (.b j)) := by
      apply protects_remove S h <;> simp
    apply protects_remove _ hbase <;> simp
  have hs : Vtx.s ∉ D := by simp [D]
  have hb : liveB D = (liveB S).erase j := by ext q; simp [liveB, D] <;> tauto
  have hv : liveV D = (liveV S).erase i := by ext q; simp [liveV, D] <;> tauto
  have hy : liveY D = liveY S := by ext q; simp [liveY, D]
  change sg (Gphi φ) D = _
  rw [protected_value _ hp hs, hb, hv, hy]

theorem liveB_regular {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S) :
    liveB S = Finset.univ := by ext j; simp [liveB, h.b_mem]

theorem clause_escape_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV S).card)
    (j : Fin φ.m) (i : Fin φ.n) (hi : i ∈ φ.clause j)
    (hiS : Vtx.f i ∈ S) :
    FirstPlayerWins (Gphi φ) (remove S .s (.a j)) := by
  have hp := regular_protected S h
  have hbcard : ((liveB S).erase j).card = φ.m - 1 := by
    rw [liveB_regular S h]
    simp
  have hbr : g (φ.m - 1) (liveV S).card = (liveV S).card % 2 := by
    unfold g; omega
  have hbr' : g (φ.m - 1) ((liveV S).card - 1) =
      ((liveV S).card - 1) % 2 := by unfold g; omega
  have hjD : Vtx.b j ∈ remove S .s (.a j) := by simp [h.b_mem]
  by_cases hz : ((liveV S).card + (liveY S).card) % 2 = 0
  · have hiD : Vtx.f i ∈ remove S .s (.a j) := by simp [hiS]
    apply winning_of_zero_reply (Gphi φ) _ (.b j) (.f i) hjD hiD
      ((adj_b j (.f i)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    rw [clause_reply_f_value S hp j i, hbcard, hbr, parity_xor]
    exact hz
  · have hvpos : 0 < (liveV S).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hvpos
    have hvS : Vtx.v v ∈ S := (Finset.mem_filter.mp hv).2
    have hvD : Vtx.v v ∈ remove S .s (.a j) := by simp [hvS]
    apply winning_of_zero_reply (Gphi φ) _ (.b j) (.v v) hjD hvD
      ((adj_b j (.v v)).mpr (Or.inr (Or.inl ⟨v, rfl⟩)))
    rw [clause_reply_v_value S hp j v, hbcard, Finset.card_erase_of_mem hv, hbr', parity_xor]
    omega

def vertexExceptional {φ : PosCNF} (S : Finset (Vertex φ)) (u w : Vertex φ) : Prop :=
  ∃ j, sameVertexEdge u w .s (.a j) ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S

theorem sameVertexEdge_swap {φ : PosCNF} (u w x y : Vertex φ) :
    sameVertexEdge u w x y ↔ sameVertexEdge w u x y := by
  unfold sameVertexEdge
  tauto

theorem vertexRegular_swap {φ : PosCNF} (u w : Vertex φ) :
    vertexRegular u w ↔ vertexRegular w u := by
  simp only [vertexRegular, sameVertexEdge_swap u w]

theorem vertexExceptional_swap {φ : PosCNF} (S : Finset (Vertex φ)) (u w : Vertex φ) :
    vertexExceptional S u w ↔ vertexExceptional S w u := by
  simp only [vertexExceptional, sameVertexEdge_swap u w]

theorem vertex_deviation_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV S).card)
    (hk : 0 < (liveY S).card) (u w : Vertex φ)
    (he : (Gphi φ).Adj u w) (hn : ¬ vertexRegular u w)
    (hx : ¬ vertexExceptional S u w) : FirstPlayerWins (Gphi φ) (remove S u w) := by
  have hp := regular_protected S h
  have hmin : min (liveB S).card (liveV S).card % 2 = 1 := by
    rw [liveB_regular S h, Finset.card_univ, Fintype.card_fin]
    omega
  have forward (u w : Vertex φ) (he : vertexEdge φ u w)
      (hn : ¬ vertexRegular u w) (hx : ¬ vertexExceptional S u w) :
      FirstPlayerWins (Gphi φ) (remove S u w) := by
    rcases he with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
      ⟨j, i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨j, i, hi, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact central_t_winning S hp hmin
    · have hnot : ¬ ∀ i ∈ φ.clause j, Vtx.f i ∉ S := by
        intro hall
        exact hx ⟨j, Or.inl ⟨rfl, rfl⟩, hall⟩
      push Not at hnot
      obtain ⟨i, hi, hiS⟩ := hnot
      exact clause_escape_winning S h hm hr j i hi hiS
    · rw [remove_swap]
      exact clause_deviation_winning S h hm hr hk j (.a j) ((adj_b j (.a j)).mpr (Or.inl rfl))
    · exact clause_deviation_winning S h hm hr hk j (.v i)
        ((adj_b j (.v i)).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
    · exact False.elim (hn (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
    · exact False.elim (hn (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact clause_deviation_winning S h hm hr hk j (.f i)
        ((adj_b j (.f i)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    · exact central_y_winning S hp i hmin
    · exact False.elim (hn (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)))
  rcases ((gphi_adj u w).mp he).2 with he | he
  · exact forward u w he hn hx
  · rw [remove_swap]
    exact forward w u he (fun hh => hn ((vertexRegular_swap w u).mp hh))
      (fun hh => hx ((vertexExceptional_swap S w u).mp hh))

theorem claim7_main (φ : PosCNF) (hm : Odd φ.m) (S : Finset (Vtx φ.n φ.m))
    (hS : ReachableByAP φ S) (hr : φ.m ≤ rCount S) (hk : 1 ≤ kCount S)
    (u w : Vtx φ.n φ.m) (huw : (Gphi φ).Adj u w)
    (hna : ¬ IsAssignMove φ u w) (hnp : ¬ IsPassMove φ u w)
    (hexc : ¬ ∃ j : Fin φ.m, s(u, w) = s(Vtx.s, Vtx.a j) ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    FirstPlayerWins (Gphi φ) (S \ {u, w}) := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  rw [rCount_eq] at hr
  rw [kCount_eq] at hk
  apply vertex_deviation_wins S (regular_invariant S hS) hm' hr (by omega) u w huw
  · intro hh
    rcases (regular_iff u w).mp hh with h | h
    · exact hna h
    · exact hnp h
  · rintro ⟨j, hj, hall⟩
    apply hexc
    refine ⟨j, ?_, hall⟩
    rw [Sym2.eq_iff]
    exact hj

theorem claim8_main (φ : PosCNF) (hm : Odd φ.m) (S : Finset (Vtx φ.n φ.m))
    (hS : ReachableByAP φ S) (hr : φ.m ≤ rCount S) (j : Fin φ.m)
    (hj : ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    ¬ FirstPlayerWins (Gphi φ) (S \ {Vtx.s, Vtx.a j}) ↔ Even (rCount S + kCount S) := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  rw [rCount_eq] at hr ⊢
  rw [kCount_eq, Nat.even_iff]
  have h := losing_iff_zero (Gphi φ) (remove S .s (.a j))
  rw [exceptional_value S (regular_invariant S hS) j hj hm' hr] at h
  exact h

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

def TW (φ : PosCNF) (U T : Finset (Fin φ.n)) (turn : Bool) : Prop :=
  if U = ∅ then PosCNF.AllSatisfied φ T
  else if turn then ∃ x, ∃ hx : x ∈ U, TW φ (U.erase x) (insert x T) false
  else ∀ x, ∀ hx : x ∈ U, TW φ (U.erase x) T true
termination_by U.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hx
  · exact Finset.card_erase_lt_of_mem hx

theorem satisfied_mono (φ : PosCNF) {T T' : Finset (Fin φ.n)}
    (h : T ⊆ T') (hs : PosCNF.AllSatisfied φ T) : PosCNF.AllSatisfied φ T' := by
  intro j
  obtain ⟨x, hx, ht⟩ := hs j
  exact ⟨x, hx, h ht⟩

theorem cnf_empty (φ : PosCNF) (T : Finset (Fin φ.n)) (turn : Bool) :
    TW φ ∅ T turn ↔ PosCNF.AllSatisfied φ T := by
  rw [TW]
  simp

theorem cnf_true (φ : PosCNF) (U T : Finset (Fin φ.n)) (hne : U ≠ ∅) :
    TW φ U T true ↔ ∃ x ∈ U, TW φ (U.erase x) (insert x T) false := by
  rw [TW]
  simp [hne]

theorem cnf_false (φ : PosCNF) (U T : Finset (Fin φ.n)) (hne : U ≠ ∅) :
    TW φ U T false ↔ ∀ x ∈ U, TW φ (U.erase x) T true := by
  rw [TW]
  simp [hne]

theorem tw_bridge (φ : PosCNF) (T F : Finset (Fin φ.n)) (b : Bool) :
    PosCNF.TrueWins φ T F b ↔ TW φ (Finset.univ \ (T ∪ F)) T b := by
  induction hn : (Finset.univ \ (T ∪ F)).card using Nat.strong_induction_on
    generalizing T F b with
  | h n ih =>
    by_cases hU : T ∪ F = Finset.univ
    · have he : Finset.univ \ (T ∪ F) = ∅ := by rw [hU]; simp
      rw [PosCNF.TrueWins, if_pos hU, he, cnf_empty]
    · have hne : Finset.univ \ (T ∪ F) ≠ ∅ := by
        intro he
        apply hU
        ext x
        by_contra hx
        have : x ∈ Finset.univ \ (T ∪ F) := by simp_all
        rw [he] at this
        simp at this
      rw [PosCNF.TrueWins, if_neg hU]
      cases b
      · rw [cnf_false φ _ _ hne]
        simp only [Bool.false_eq_true, if_false]
        constructor
        · intro h x hx
          have hx' : x ∉ T ∪ F := by simpa using hx
          have hc := h x hx'
          have heq : Finset.univ \ (T ∪ insert x F) = (Finset.univ \ (T ∪ F)).erase x := by
            ext y; simp <;> tauto
          have hlt : (Finset.univ \ (T ∪ insert x F)).card < n := by
            rw [heq, ← hn]; exact Finset.card_erase_lt_of_mem hx
          rw [← heq]
          exact (ih _ hlt T (insert x F) true rfl).mp hc
        · intro h x hx'
          have hx : x ∈ Finset.univ \ (T ∪ F) := by simpa using hx'
          have heq : Finset.univ \ (T ∪ insert x F) = (Finset.univ \ (T ∪ F)).erase x := by
            ext y; simp <;> tauto
          have hlt : (Finset.univ \ (T ∪ insert x F)).card < n := by
            rw [heq, ← hn]; exact Finset.card_erase_lt_of_mem hx
          apply (ih _ hlt T (insert x F) true rfl).mpr
          rw [heq]
          exact h x hx
      · rw [cnf_true φ _ _ hne]
        simp only [if_true]
        constructor
        · rintro ⟨x, hx', hc⟩
          have hx : x ∈ Finset.univ \ (T ∪ F) := by simpa using hx'
          have heq : Finset.univ \ (insert x T ∪ F) = (Finset.univ \ (T ∪ F)).erase x := by
            ext y; simp <;> tauto
          have hlt : (Finset.univ \ (insert x T ∪ F)).card < n := by
            rw [heq, ← hn]; exact Finset.card_erase_lt_of_mem hx
          refine ⟨x, hx, ?_⟩
          rw [← heq]
          exact (ih _ hlt (insert x T) F false rfl).mp hc
        · rintro ⟨x, hx, hc⟩
          have hx' : x ∉ T ∪ F := by simpa using hx
          have heq : Finset.univ \ (insert x T ∪ F) = (Finset.univ \ (T ∪ F)).erase x := by
            ext y; simp <;> tauto
          have hlt : (Finset.univ \ (insert x T ∪ F)).card < n := by
            rw [heq, ← hn]; exact Finset.card_erase_lt_of_mem hx
          refine ⟨x, hx', ?_⟩
          apply (ih _ hlt (insert x T) F false rfl).mpr
          rw [heq]
          exact hc

theorem cnf_of_satisfied (φ : PosCNF) (U T : Finset (Fin φ.n))
    (turn : Bool) (hs : PosCNF.AllSatisfied φ T) : TW φ U T turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T turn).mpr hs
    · cases turn
      · apply (cnf_false φ U T he).mpr
        intro x hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ hs rfl
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        apply (cnf_true φ U T he).mpr
        refine ⟨x, hx, ?_⟩
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _
          (satisfied_mono φ (Finset.subset_insert _ _) hs) rfl

theorem cnf_mono (φ : PosCNF) (U T T' : Finset (Fin φ.n))
    (turn : Bool) (hTT : T ⊆ T')
    (hw : TW φ U T turn) : TW φ U T' turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T T' turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T' turn).mpr (satisfied_mono φ hTT ((cnf_empty φ T turn).mp hw))
    · cases turn
      · apply (cnf_false φ U T' he).mpr
        intro x hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ _ hTT
          ((cnf_false φ U T he).mp hw x hx) rfl
      · obtain ⟨x, hx, hw⟩ := (cnf_true φ U T he).mp hw
        apply (cnf_true φ U T' he).mpr
        refine ⟨x, hx, ?_⟩
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ _
          (Finset.insert_subset_insert x hTT) hw rfl

theorem cnf_strategy_stealing (φ : PosCNF) (U T : Finset (Fin φ.n)) :
    (∀ x ∈ U, ∀ turn : Bool, TW φ U T turn →
      TW φ (U.erase x) (insert x T) turn) ∧
    (∀ x ∈ U, ∀ turn : Bool, TW φ (U.erase x) T turn →
      TW φ U T turn) ∧
    (TW φ U T false → TW φ U T true) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T with
  | h n ih =>
    have smaller (x : Fin φ.n) (hx : x ∈ U) (T' : Finset (Fin φ.n)) :=
      ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) (U.erase x) T' rfl
    have giveTrue : ∀ x ∈ U, ∀ turn : Bool, TW φ U T turn →
        TW φ (U.erase x) (insert x T) turn := by
      intro x hx turn hw
      have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      cases turn
      · by_cases he : U.erase x = ∅
        · have hchild := (cnf_false φ U T hne).mp hw x hx
          rw [he] at hchild ⊢
          exact (cnf_empty φ _ false).mpr
            (satisfied_mono φ (Finset.subset_insert _ _) ((cnf_empty φ _ true).mp hchild))
        · apply (cnf_false φ (U.erase x) (insert x T) he).mpr
          intro y hy
          obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          have hchild := (cnf_false φ U T hne).mp hw y hyU
          have hwin := (smaller y hyU T).1 x hx' true hchild
          simpa only [Finset.erase_right_comm] using hwin
      · obtain ⟨y, hy, hw⟩ := (cnf_true φ U T hne).mp hw
        by_cases hyx : y = x
        · subst y
          exact (smaller x hx (insert x T)).2.2 hw
        · have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          have he : U.erase x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨y, hy'⟩
          apply (cnf_true φ (U.erase x) (insert x T) he).mpr
          refine ⟨y, hy', ?_⟩
          have hwin := (smaller y hy (insert y T)).1 x hx' false hw
          simpa only [Finset.erase_right_comm, Finset.insert_comm] using hwin
    have giveFalse : ∀ x ∈ U, ∀ turn : Bool, TW φ (U.erase x) T turn →
        TW φ U T turn := by
      intro x hx turn hw
      have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      by_cases he : U.erase x = ∅
      · rw [he] at hw
        exact cnf_of_satisfied φ U T turn ((cnf_empty φ T turn).mp hw)
      · cases turn
        · apply (cnf_false φ U T hne).mpr
          intro y hy
          by_cases hyx : y = x
          · subst y
            exact (smaller x hx T).2.2 hw
          · have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
            have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
            have hchild := (cnf_false φ (U.erase x) T he).mp hw y hy'
            apply (smaller y hy T).2.1 x hx' true
            simpa only [Finset.erase_right_comm] using hchild
        · obtain ⟨y, hy, hchild⟩ := (cnf_true φ (U.erase x) T he).mp hw
          obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          apply (cnf_true φ U T hne).mpr
          refine ⟨y, hyU, ?_⟩
          apply (smaller y hyU (insert y T)).2.1 x hx' false
          simpa only [Finset.erase_right_comm] using hchild
    refine ⟨giveTrue, giveFalse, ?_⟩
    intro hw
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T true).mpr ((cnf_empty φ T false).mp hw)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact (cnf_true φ U T he).mpr ⟨x, hx, giveTrue x hx false hw⟩

theorem cnf_turn_from_pass (φ : PosCNF) (U T : Finset (Fin φ.n))
    (hw : TW φ U T false) : TW φ U T true :=
  (cnf_strategy_stealing φ U T).2.2 hw

theorem regular_deviation_wins {φ : PosCNF} (S : Finset (Vertex φ))
    (hS : VertexReachable φ S) (hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card) (hk : 0 < (liveY S).card)
    (u w : Vertex φ) (_hu : u ∈ S) (_hw : w ∈ S)
    (he : (Gphi φ).Adj u w) (hn : ¬ vertexRegular u w)
    (hx : ¬ vertexExceptional S u w) : FirstPlayerWins (Gphi φ) (remove S u w) :=
  vertex_deviation_wins S (regular_invariant S hS) hm hr hk u w he hn hx

theorem regular_exceptional_losing {φ : PosCNF} (S : Finset (Vertex φ))
    (hS : VertexReachable φ S) (hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card) (j : Fin φ.m)
    (hj : ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    ¬ FirstPlayerWins (Gphi φ) (remove S .s (.a j)) ↔
      ((liveV S).card + (liveY S).card) % 2 = 0 := by
  rw [losing_iff_zero, exceptional_value S (regular_invariant S hS) j hj hm hr]

@[simp] theorem vIdx_inj {φ : PosCNF} (i j : Fin φ.n) :
    vIdx φ.m i = vIdx φ.m j ↔ i = j := by simp [vIdx, Fin.ext_iff]

def pending {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin φ.n) :=
  Finset.univ.filter fun i => Vtx.v (vIdx φ.m i) ∈ S

def trueVars {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin φ.n) :=
  Finset.univ.filter fun i => Vtx.v (vIdx φ.m i) ∉ S ∧ Vtx.f i ∈ S

theorem regular_vf {φ : PosCNF} (S : Finset (Vertex φ)) (h : VertexReachable φ S) :
    ∀ i, Vtx.v (vIdx φ.m i) ∈ S → Vtx.f i ∈ S := by
  refine reach_ind (P := fun S => ∀ i, Vtx.v (vIdx φ.m i) ∈ S → Vtx.f i ∈ S) ?_ ?_ h
  · simp
  · intro S u w _ ih _ _ _ hr
    rcases hr with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      intro i hi
      have hiS := remove_subset S _ _ hi
      have hf := ih i hiS
      simp_all [vIdx, Fin.ext_iff]

theorem pending_true_move {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n) :
    pending (remove S (.v (vIdx φ.m i)) (.ti (vIdx φ.m i))) = (pending S).erase i := by
  ext j
  simp [pending] <;> tauto

theorem trueVars_true_move {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n)
    (hf : Vtx.f i ∈ S) :
    trueVars (remove S (.v (vIdx φ.m i)) (.ti (vIdx φ.m i))) = insert i (trueVars S) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [trueVars, hf]
  · simp [trueVars, hj]

theorem pending_false_move {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n) :
    pending (remove S (.v (vIdx φ.m i)) (.f i)) = (pending S).erase i := by
  ext j
  simp [pending] <;> tauto

theorem trueVars_false_move {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n)
    (hv : Vtx.v (vIdx φ.m i) ∈ S) :
    trueVars (remove S (.v (vIdx φ.m i)) (.f i)) = trueVars S := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [trueVars, hv]
  · simp [trueVars, hj]

theorem pending_reserve_move {φ : PosCNF} (S : Finset (Vertex φ))
    (i : Fin (Rc φ.n φ.m)) (hi : φ.n ≤ i.val) :
    pending (remove S (.v i) (.ti i)) = pending S := by
  ext j
  have hji : vIdx φ.m j ≠ i := by
    intro hh
    have he := congrArg Fin.val hh
    have := j.isLt
    simp only [vIdx] at he
    omega
  simp [pending, hji]

theorem trueVars_reserve_move {φ : PosCNF} (S : Finset (Vertex φ))
    (i : Fin (Rc φ.n φ.m)) (hi : φ.n ≤ i.val) :
    trueVars (remove S (.v i) (.ti i)) = trueVars S := by
  ext j
  have hji : vIdx φ.m j ≠ i := by
    intro hh
    have he := congrArg Fin.val hh
    have := j.isLt
    simp only [vIdx] at he
    omega
  simp [trueVars, hji]

theorem pending_pass_move {φ : PosCNF} (S : Finset (Vertex φ))
    (i : Fin (Kc φ.n)) :
    pending (remove S (.y i) (.z i)) = pending S := by ext j; simp [pending]

theorem trueVars_pass_move {φ : PosCNF} (S : Finset (Vertex φ))
    (i : Fin (Kc φ.n)) :
    trueVars (remove S (.y i) (.z i)) = trueVars S := by ext j; simp [trueVars]

theorem cnf_possible (φ : PosCNF) (U T : Finset (Fin φ.n)) (turn : Bool)
    (hw : TW φ U T turn) : PosCNF.AllSatisfied φ (T ∪ U) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      simpa using (cnf_empty φ T turn).mp hw
    · cases turn
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hchild := (cnf_false φ U T he).mp hw i hi
        have hs := ih _ (hn ▸ Finset.card_erase_lt_of_mem hi) _ _ _ hchild rfl
        apply satisfied_mono φ _ hs
        exact Finset.union_subset_union_right (Finset.erase_subset _ _)
      · obtain ⟨i, hi, hchild⟩ := (cnf_true φ U T he).mp hw
        have hs := ih _ (hn ▸ Finset.card_erase_lt_of_mem hi) _ _ _ hchild rfl
        apply satisfied_mono φ _ hs
        intro j hj
        simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
        rcases hj with (rfl | hj) | hj
        · exact Or.inr hi
        · exact Or.inl hj
        · exact Or.inr (Finset.mem_of_mem_erase hj)

theorem cnf_winning_no_exhausted {φ : PosCNF} (S : Finset (Vertex φ))
    (hS : VertexReachable φ S) (turn : Bool)
    (hw : TW φ (pending S) (trueVars S) turn)
    (j : Fin φ.m) : ∃ i ∈ φ.clause j, Vtx.f i ∈ S := by
  have hpossible := cnf_possible φ (pending S) (trueVars S) turn hw
  obtain ⟨i, hi, himem⟩ := hpossible j
  refine ⟨i, hi, ?_⟩
  rcases Finset.mem_union.mp himem with ht | hu
  · exact (Finset.mem_filter.mp ht).2.2
  · exact regular_vf S hS i (Finset.mem_filter.mp hu).2

theorem exhausted_after_assignment {φ : PosCNF} (S : Finset (Vertex φ))
    (hU : pending S = ∅) (hs : ¬ PosCNF.AllSatisfied φ (trueVars S)) :
    ∃ j : Fin φ.m, ∀ i ∈ φ.clause j, Vtx.f i ∉ S := by
  unfold PosCNF.AllSatisfied at hs
  push Not at hs
  obtain ⟨j, hj⟩ := hs
  refine ⟨j, ?_⟩
  intro i hi hf
  have hv : Vtx.v (vIdx φ.m i) ∉ S := by
    intro hv
    have hm : i ∈ pending S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    simp [hU] at hm
  exact hj i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hf⟩)

inductive RegularEffect {φ : PosCNF} (S D : Finset (Vertex φ)) : Prop
  | setTrue (i : Fin φ.n) (hi : i ∈ pending S)
      (hU : pending D = (pending S).erase i) (hT : trueVars D = insert i (trueVars S))
      (hr : (liveV D).card + 1 = (liveV S).card) (hk : (liveY D).card = (liveY S).card)
  | setFalse (i : Fin φ.n) (hi : i ∈ pending S)
      (hU : pending D = (pending S).erase i) (hT : trueVars D = trueVars S)
      (hr : (liveV D).card + 1 = (liveV S).card) (hk : (liveY D).card = (liveY S).card)
  | passV (hU : pending D = pending S) (hT : trueVars D = trueVars S)
      (hr : (liveV D).card + 1 = (liveV S).card) (hk : (liveY D).card = (liveY S).card)
  | passY (hU : pending D = pending S) (hT : trueVars D = trueVars S)
      (hr : (liveV D).card = (liveV S).card) (hk : (liveY D).card + 1 = (liveY S).card)

theorem liveV_remove_vt {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin (Rc φ.n φ.m)) :
    liveV (remove S (.v i) (.ti i)) = (liveV S).erase i := by
  ext j; simp [liveV] <;> tauto

theorem effect_vt {φ : PosCNF} (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (i : Fin (Rc φ.n φ.m)) (hi : Vtx.v i ∈ S) :
    RegularEffect S (remove S (.v i) (.ti i)) := by
  have hr : (liveV (remove S (.v i) (.ti i))).card + 1 = (liveV S).card := by
    rw [liveV_remove_vt]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hk : (liveY (remove S (.v i) (.ti i))).card = (liveY S).card := by
    congr 1; ext j; simp [liveY]
  by_cases hiv : i.val < φ.n
  · let j : Fin φ.n := ⟨i.val, hiv⟩
    have hij : vIdx φ.m j = i := Fin.ext rfl
    have hj : j ∈ pending S := by simp [pending, hij, hi]
    have hf := regular_vf S hS j (hij.symm ▸ hi)
    rw [← hij] at hr hk ⊢
    exact .setTrue j hj (pending_true_move S j) (trueVars_true_move S j hf) hr hk
  · exact .passV (pending_reserve_move S i (by omega))
      (trueVars_reserve_move S i (by omega)) hr hk

theorem liveV_remove_vf {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n) :
    liveV (remove S (.v (vIdx φ.m i)) (.f i)) = (liveV S).erase (vIdx φ.m i) := by
  ext j; simp [liveV] <;> tauto

theorem effect_vf {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n)
    (hi : Vtx.v (vIdx φ.m i) ∈ S) :
    RegularEffect S (remove S (.v (vIdx φ.m i)) (.f i)) := by
  have hiU : i ∈ pending S := by simp [pending, hi]
  have hr : (liveV (remove S (.v (vIdx φ.m i)) (.f i))).card + 1 = (liveV S).card := by
    rw [liveV_remove_vf]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hk : (liveY (remove S (.v (vIdx φ.m i)) (.f i))).card = (liveY S).card := by
    congr 1; ext j; simp [liveY]
  exact .setFalse i hiU (pending_false_move S i) (trueVars_false_move S i hi) hr hk

theorem effect_yz {φ : PosCNF} (S : Finset (Vertex φ))
    (i : Fin (Kc φ.n)) (hi : Vtx.y i ∈ S) :
    RegularEffect S (remove S (.y i) (.z i)) := by
  have hr : (liveV (remove S (.y i) (.z i))).card = (liveV S).card := by
    congr 1; ext j; simp [liveV]
  have hk : (liveY (remove S (.y i) (.z i))).card + 1 = (liveY S).card := by
    have he : liveY (remove S (.y i) (.z i)) = (liveY S).erase i := by
      ext j; simp [liveY] <;> tauto
    rw [he]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  exact .passY (pending_pass_move S i) (trueVars_pass_move S i) hr hk

theorem regular_effect {φ : PosCNF} (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (u w : Vertex φ) (hu : u ∈ S) (hw : w ∈ S) (hr : vertexRegular u w) :
    RegularEffect S (remove S u w) := by
  rcases hr with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact effect_vt S hS i hu
  · rw [remove_swap]; exact effect_vt S hS i hw
  · exact effect_vf S i hu
  · rw [remove_swap]; exact effect_vf S i hw
  · exact effect_yz S i hu
  · rw [remove_swap]; exact effect_yz S i hw

theorem effect_pending_le {φ : PosCNF} {S D : Finset (Vertex φ)} (h : RegularEffect S D) :
    (pending D).card ≤ (pending S).card := by
  cases h with
  | setTrue i hi hU hT hr hk => rw [hU]; exact Finset.card_erase_le
  | setFalse i hi hU hT hr hk => rw [hU]; exact Finset.card_erase_le
  | passV hU hT hr hk => rw [hU]
  | passY hU hT hr hk => rw [hU]

theorem false_after_regular {φ : PosCNF} {S D : Finset (Vertex φ)} (h : RegularEffect S D)
    (hw : ¬ TW φ (pending S) (trueVars S) true) :
    ¬ TW φ (pending D) (trueVars D) false := by
  cases h with
  | setTrue i hi hU hT hr hk =>
    rw [hU, hT]
    intro hw'
    exact hw ((cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩)).mpr ⟨i, hi, hw'⟩)
  | setFalse i hi hU hT hr hk =>
    rw [hU, hT]
    intro hw'
    apply hw
    apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩)).mpr
    exact ⟨i, hi, cnf_mono φ _ _ _ false (Finset.subset_insert _ _) hw'⟩
  | passV hU hT hr hk =>
    rw [hU, hT]
    intro hw'
    exact hw (cnf_turn_from_pass φ _ _ hw')
  | passY hU hT hr hk =>
    rw [hU, hT]
    intro hw'
    exact hw (cnf_turn_from_pass φ _ _ hw')

theorem effect_satisfied {φ : PosCNF} {S D : Finset (Vertex φ)} (h : RegularEffect S D)
    (hs : PosCNF.AllSatisfied φ (trueVars S)) : PosCNF.AllSatisfied φ (trueVars D) := by
  cases h with
  | setTrue i hi hU hT hr hk => rw [hT]; exact satisfied_mono φ (Finset.subset_insert _ _) hs
  | setFalse i hi hU hT hr hk => rwa [hT]
  | passV hU hT hr hk => rwa [hT]
  | passY hU hT hr hk => rwa [hT]

theorem effect_counts {φ : PosCNF} {S D : Finset (Vertex φ)} (h : RegularEffect S D) :
    ((liveV D).card + 1 = (liveV S).card ∧ (liveY D).card = (liveY S).card) ∨
    ((liveV D).card = (liveV S).card ∧ (liveY D).card + 1 = (liveY S).card) := by
  cases h with
  | setTrue i hi hU hT hr hk => exact Or.inl ⟨hr, hk⟩
  | setFalse i hi hU hT hr hk => exact Or.inl ⟨hr, hk⟩
  | passV hU hT hr hk => exact Or.inl ⟨hr, hk⟩
  | passY hU hT hr hk => exact Or.inr ⟨hr, hk⟩

theorem true_after_regular {φ : PosCNF} {S D : Finset (Vertex φ)} (h : RegularEffect S D)
    (hw : TW φ (pending S) (trueVars S) false) :
    TW φ (pending D) (trueVars D) true := by
  cases h with
  | setTrue i hi hU hT hr hk =>
    rw [hU, hT]
    apply cnf_mono φ _ _ _ true (Finset.subset_insert _ _)
    exact (cnf_false φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩)).mp hw i hi
  | setFalse i hi hU hT hr hk =>
    rw [hU, hT]
    exact (cnf_false φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩)).mp hw i hi
  | passV hU hT hr hk => rw [hU, hT]; exact cnf_turn_from_pass φ _ _ hw
  | passY hU hT hr hk => rw [hU, hT]; exact cnf_turn_from_pass φ _ _ hw

theorem false_resources_after_regular {φ : PosCNF} {S D : Finset (Vertex φ)}
    (h : RegularEffect S D)
    (hr : φ.m + 2 * (pending S).card + 2 ≤ (liveV S).card)
    (hk : (pending S).card + 2 ≤ (liveY S).card)
    (hp : ((liveV S).card + (liveY S).card) % 2 = 1) :
    φ.m + 2 * (pending D).card + 1 ≤ (liveV D).card ∧
    (pending D).card + 1 ≤ (liveY D).card ∧
    ((liveV D).card + (liveY D).card) % 2 = 0 := by
  cases h with
  | setTrue i hi hU hT hv hy =>
    have hcard := Finset.card_erase_add_one hi
    rw [← hU] at hcard
    omega
  | setFalse i hi hU hT hv hy =>
    have hcard := Finset.card_erase_add_one hi
    rw [← hU] at hcard
    omega
  | passV hU hT hv hy => rw [hU]; omega
  | passY hU hT hv hy => rw [hU]; omega

theorem adjacent_vt {φ : PosCNF} (i : Fin (Rc φ.n φ.m)) :
    (Gphi φ).Adj (.v i) (.ti i) :=
  ((adj_vt i (.v i)).mpr rfl).symm

theorem adjacent_vf {φ : PosCNF} (i : Fin φ.n) :
    (Gphi φ).Adj (.v (vIdx φ.m i)) (.f i) :=
  (gphi_adj _ _).mpr ⟨by simp,
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))⟩

theorem adjacent_bv {φ : PosCNF} (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    (Gphi φ).Adj (.b j) (.v i) :=
  (adj_b j _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))

theorem false_simulation {φ : PosCNF} (hm : φ.m % 2 = 1)
    (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (hf : ¬ TW φ (pending S) (trueVars S) true)
    (hr : φ.m + 2 * (pending S).card + 2 ≤ (liveV S).card)
    (hk : (pending S).card + 2 ≤ (liveY S).card)
    (hp : ((liveV S).card + (liveY S).card) % 2 = 1) :
    ¬ FirstPlayerWins (Gphi φ) S := by
  generalize hn : (pending S).card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hw
    obtain ⟨u, hu, w, hw, he, hlose⟩ := (winning_iff_move _ _).mp hw
    apply hlose
    by_cases hreg : vertexRegular u w
    · let D := remove S u w
      have hD : VertexReachable φ D := VertexReachable.step' hS hu hw he hreg
      have hDI := regular_invariant D hD
      have heff : RegularEffect S D := regular_effect S hS u w hu hw hreg
      have hfalse := false_after_regular heff hf
      obtain ⟨hrD, hkD, hpD⟩ := false_resources_after_regular heff hr hk hp
      by_cases hex : ∃ j : Fin φ.m, ∀ i ∈ φ.clause j, Vtx.f i ∉ D
      · obtain ⟨j, hj⟩ := hex
        apply (winning_iff_move _ D).mpr
        refine ⟨.s, hDI.s_mem, .a j, hDI.a_mem j,
          (adj_s (.a j)).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), ?_⟩
        exact (regular_exceptional_losing D hD hm (by omega) j hj).mpr hpD
      · have hne : pending D ≠ ∅ := by
          intro hempty
          apply hex
          apply exhausted_after_assignment D hempty
          intro hs
          apply hfalse
          rw [hempty]
          exact (cnf_empty φ _ false).mpr hs
        rw [cnf_false φ _ _ hne] at hfalse
        push Not at hfalse
        obtain ⟨i, hi, hfi⟩ := hfalse
        have hiv : Vtx.v (vIdx φ.m i) ∈ D := (Finset.mem_filter.mp hi).2
        have hif : Vtx.f i ∈ D := regular_vf D hD i hiv
        have hie : (Gphi φ).Adj (.v (vIdx φ.m i)) (.f i) := adjacent_vf i
        have hir : vertexRegular (.v (vIdx φ.m i)) (.f i) :=
          Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
        let E := remove D (.v (vIdx φ.m i)) (.f i)
        have hE : VertexReachable φ E := VertexReachable.step' hD hiv hif hie hir
        have hUE : pending E = (pending D).erase i := pending_false_move D i
        have hTE : trueVars E = trueVars D := trueVars_false_move D i hiv
        have hcard : (pending E).card + 1 = (pending D).card := by
          rw [hUE]; exact Finset.card_erase_add_one hi
        have hVE : (liveV E).card + 1 = (liveV D).card := by
          rw [liveV_remove_vf]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩)
        have hYE : (liveY E).card = (liveY D).card := by
          congr 1; ext j; simp [E, liveY]
        have hle := effect_pending_le heff
        have hEloss : ¬ FirstPlayerWins (Gphi φ) E := by
          apply ih (pending E).card (by omega) E hE
          · simpa only [hUE, hTE] using hfi
          · omega
          · omega
          · omega
          · rfl
        exact (winning_iff_move _ D).mpr ⟨_, hiv, _, hif, hie, hEloss⟩
    · by_cases hx : vertexExceptional S u w
      · obtain ⟨j, hsame, hj⟩ := hx
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_contra hl
          have hz := (regular_exceptional_losing S hS hm (by omega) j hj).mp hl
          omega
        · rw [remove_swap]
          by_contra hl
          have hz := (regular_exceptional_losing S hS hm (by omega) j hj).mp hl
          omega
      · exact regular_deviation_wins S hS hm (by omega) (by omega) u w hu hw he hreg hx

theorem init_pending {φ : PosCNF} : pending (Finset.univ : Finset (Vertex φ)) = Finset.univ := by
  ext i; simp [pending]

theorem init_trueVars {φ : PosCNF} : trueVars (Finset.univ : Finset (Vertex φ)) = ∅ := by
  ext i; simp [trueVars]

theorem init_liveV {φ : PosCNF} :
    (liveV (Finset.univ : Finset (Vertex φ))).card = Rc φ.n φ.m := by
  simp [liveV]

theorem init_liveY {φ : PosCNF} :
    (liveY (Finset.univ : Finset (Vertex φ))).card = Kc φ.n := by
  simp [liveY]

theorem init_tw (φ : PosCNF) :
    posCNF φ ↔ TW φ (pending (Finset.univ : Finset (Vertex φ)))
      (trueVars (Finset.univ : Finset (Vertex φ))) true := by
  rw [init_pending, init_trueVars, posCNF, tw_bridge]
  simp

theorem claim9_main (φ : PosCNF) (hm : Odd φ.m) (hF : ¬ posCNF φ) :
    ¬ FirstPlayerWins (Gphi φ) Finset.univ := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  apply false_simulation hm' Finset.univ ReachableByAP.start
  · rwa [← init_tw]
  · rw [init_pending, init_liveV, Finset.card_univ, Fintype.card_fin]; unfold Rc; omega
  · rw [init_pending, init_liveY, Finset.card_univ, Fintype.card_fin]; unfold Kc; omega
  · rw [init_liveV, init_liveY]; unfold Rc Kc; omega

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

structure EndgamePosition {φ : PosCNF} (S : Finset (Vertex φ)) : Prop where
  guarded : Protected S
  s_mem : Vtx.s ∈ S
  t_mem : Vtx.t ∈ S
  noY : ∀ i, Vtx.y i ∉ S
  covered : ∀ j, Vtx.b j ∈ S →
    ∃ i ∈ φ.clause j, Vtx.f i ∈ S ∧ Vtx.v (vIdx φ.m i) ∉ S

theorem EndgamePosition.liveY_empty {φ : PosCNF} {S : Finset (Vertex φ)}
    (h : EndgamePosition S) : liveY S = ∅ := by
  ext i; simp [liveY, h.noY]

theorem EndgamePosition.remove_vt {φ : PosCNF} {S : Finset (Vertex φ)}
    (h : EndgamePosition S) (i : Fin (Rc φ.n φ.m)) :
    EndgamePosition (remove S (.v i) (.ti i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply protects_remove S h.guarded <;> simp
  · simpa using h.s_mem
  · simpa using h.t_mem
  · intro j; simp [h.noY]
  · intro j hj
    have hjS := (remove_subset S (.v i) (.ti i)) hj
    obtain ⟨k, hk, hf, hv⟩ := h.covered j hjS
    exact ⟨k, hk, by simpa using hf,
      fun hm => hv ((remove_subset S (.v i) (.ti i)) hm)⟩

theorem EndgamePosition.remove_vf {φ : PosCNF} {S : Finset (Vertex φ)}
    (h : EndgamePosition S) (i : Fin φ.n) (hi : Vtx.v (vIdx φ.m i) ∈ S) :
    EndgamePosition (remove S (.v (vIdx φ.m i)) (.f i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply protects_remove S h.guarded <;> simp
  · simpa using h.s_mem
  · simpa using h.t_mem
  · intro j; simp [h.noY]
  · intro j hj
    have hjS := (remove_subset S (.v (vIdx φ.m i)) (.f i)) hj
    obtain ⟨k, hk, hf, hv⟩ := h.covered j hjS
    have hki : k ≠ i := by rintro rfl; exact hv hi
    exact ⟨k, hk, by simpa [hki] using hf,
      fun hm => hv ((remove_subset S (.v (vIdx φ.m i)) (.f i)) hm)⟩

theorem EndgamePosition.remove_bv {φ : PosCNF} {S : Finset (Vertex φ)}
    (h : EndgamePosition S) (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    EndgamePosition (remove S (.b j) (.v i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply protects_remove S h.guarded <;> simp
  · simpa using h.s_mem
  · simpa using h.t_mem
  · intro k; simp [h.noY]
  · intro k hk
    have hkS := (remove_subset S (.b j) (.v i)) hk
    obtain ⟨l, hl, hf, hv⟩ := h.covered k hkS
    exact ⟨l, hl, by simpa using hf,
      fun hm => hv ((remove_subset S (.b j) (.v i)) hm)⟩

theorem liveB_remove_vt {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin (Rc φ.n φ.m)) :
    liveB (remove S (.v i) (.ti i)) = liveB S := by
  ext j; simp [liveB]

theorem liveB_remove_vf {φ : PosCNF} (S : Finset (Vertex φ)) (i : Fin φ.n) :
    liveB (remove S (.v (vIdx φ.m i)) (.f i)) = liveB S := by
  ext j; simp [liveB]

theorem liveV_remove_bv {φ : PosCNF} (S : Finset (Vertex φ))
    (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    liveV (remove S (.b j) (.v i)) = (liveV S).erase i := by
  ext k; simp [liveV] <;> tauto

theorem liveB_remove_bv {φ : PosCNF} (S : Finset (Vertex φ))
    (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    liveB (remove S (.b j) (.v i)) = (liveB S).erase j := by
  ext k; simp [liveB] <;> tauto

theorem endgame_bsmall_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : EndgamePosition S)
    (hb : (liveB S).card % 2 = 1) (hv : (liveV S).card % 2 = 0)
    (j : Fin φ.m) (hj : Vtx.b j ∈ S)
    (x : Vertex φ) (hx : x = .a j ∨ ∃ i, x = .f i) :
    FirstPlayerWins (Gphi φ) (remove S (.b j) x) := by
  have hp : Protected (remove S (.b j) x) := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> apply protects_remove S h.guarded <;> simp
  have hs : Vtx.s ∈ remove S (.b j) x := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> simpa using h.s_mem
  have ht : Vtx.t ∈ remove S (.b j) x := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> simpa using h.t_mem
  have hB : liveB (remove S (.b j) x) = (liveB S).erase j := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> (ext k; simp [liveB] <;> tauto)
  have hV : liveV (remove S (.b j) x) = liveV S := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> (ext k; simp [liveV])
  have hY : liveY (remove S (.b j) x) = ∅ := by
    rcases hx with rfl | ⟨i, rfl⟩ <;> (ext k; simp [liveY, h.noY])
  have hcard : ((liveB S).erase j).card + 1 = (liveB S).card :=
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  apply winning_of_zero_reply _ _ .s .t hs ht ((adj_s .t).mpr (Or.inl rfl))
  rw [central_t_value _ hp, hB, hV, hY]
  have hg : g ((liveB S).erase j).card (liveV S).card = 0 := by unfold g; omega
  simp only [hg, Finset.card_empty, Nat.zero_mod]; decide

theorem endgame_central_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : EndgamePosition S)
    (hb : (liveB S).card % 2 = 1) (hv : (liveV S).card % 2 = 0)
    (hlt : (liveV S).card < (liveB S).card) :
    FirstPlayerWins (Gphi φ) (remove S .s .t) := by
  apply winning_of_value_ne_zero
  rw [central_t_value S h.guarded, h.liveY_empty]
  have hg : g (liveB S).card (liveV S).card = 1 := by unfold g; omega
  simp only [hg, Finset.card_empty, Nat.zero_mod]; decide

theorem endgame_clause_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : EndgamePosition S)
    (hb : (liveB S).card % 2 = 1) (hv : (liveV S).card % 2 = 0)
    (hlt : (liveV S).card < (liveB S).card) (j : Fin φ.m) :
    FirstPlayerWins (Gphi φ) (remove S .s (.a j)) := by
  by_cases hj : Vtx.b j ∈ S
  · obtain ⟨i, hi, hif, _⟩ := h.covered j hj
    have hjD : Vtx.b j ∈ remove S .s (.a j) := by simp [hj]
    have hiD : Vtx.f i ∈ remove S .s (.a j) := by simp [hif]
    apply winning_of_zero_reply _ _ (.b j) (.f i) hjD hiD
      ((adj_b j _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    rw [clause_reply_f_value S h.guarded, h.liveY_empty]
    have hcard : ((liveB S).erase j).card + 1 = (liveB S).card :=
      Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hg : g ((liveB S).erase j).card (liveV S).card = 0 := by unfold g; omega
    simp only [hg, Finset.card_empty, Nat.zero_mod]; decide
  · have hp : Protected (remove S .s (.a j)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkS := (remove_subset S .s (.a j)) hk
        have hkj : k ≠ j := by rintro rfl; exact hj hkS
        simpa [hkj] using h.guarded.clause k hkS
      · intro i hi
        have hiS := (remove_subset S .s (.a j)) hi
        simpa using h.guarded.varLeaf i hiS
      · intro i hi
        exact False.elim (h.noY i ((remove_subset S .s (.a j)) hi))
    have hB : liveB (remove S .s (.a j)) = liveB S := by ext k; simp [liveB]
    have hV : liveV (remove S .s (.a j)) = liveV S := by ext k; simp [liveV]
    have hY : liveY (remove S .s (.a j)) = ∅ := by ext k; simp [liveY, h.noY]
    apply winning_of_value_ne_zero
    rw [protected_value _ hp (by simp), hB, hV, hY]
    have hg : g (liveB S).card (liveV S).card = 1 := by unfold g; omega
    simp only [hg, Finset.card_empty, Nat.zero_mod]; decide

theorem endgame_losing {φ : PosCNF} (S : Finset (Vertex φ)) (h : EndgamePosition S)
    (hb : (liveB S).card % 2 = 1) (hv : (liveV S).card % 2 = 0)
    (hlt : (liveV S).card < (liveB S).card) : ¬ FirstPlayerWins (Gphi φ) S := by
  generalize hn : (liveV S).card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have reply_v (D : Finset (Vertex φ)) (hD : EndgamePosition D)
        (hB : (liveB D).card = (liveB S).card)
        (hV : (liveV D).card + 1 = (liveV S).card) : FirstPlayerWins (Gphi φ) D := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (liveV D).card by omega)
      have hiS : Vtx.v i ∈ D := (Finset.mem_filter.mp hi).2
      have hcard := Finset.card_erase_add_one hi
      apply (winning_iff_move _ _).mpr
      refine ⟨_, hiS, _, hD.guarded.varLeaf i hiS, adjacent_vt i, ?_⟩
      apply ih ((liveV D).erase i).card (by omega) _ (hD.remove_vt i)
      · rwa [liveB_remove_vt, hB]
      · rw [liveV_remove_vt]; omega
      · rw [liveV_remove_vt, liveB_remove_vt]; omega
      · rw [liveV_remove_vt]
    have reply_bv (D : Finset (Vertex φ)) (hD : EndgamePosition D)
        (hB : (liveB D).card + 1 = (liveB S).card)
        (hV : (liveV D).card + 1 = (liveV S).card) : FirstPlayerWins (Gphi φ) D := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (liveV D).card by omega)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (liveB D).card by omega)
      have hiS : Vtx.v i ∈ D := (Finset.mem_filter.mp hi).2
      have hjS : Vtx.b j ∈ D := (Finset.mem_filter.mp hj).2
      have hcv := Finset.card_erase_add_one hi
      have hcb := Finset.card_erase_add_one hj
      apply (winning_iff_move _ _).mpr
      refine ⟨_, hjS, _, hiS, adjacent_bv j i, ?_⟩
      apply ih ((liveV D).erase i).card (by omega) _ (hD.remove_bv j i)
      · rw [liveB_remove_bv]; omega
      · rw [liveV_remove_bv]; omega
      · rw [liveV_remove_bv, liveB_remove_bv]; omega
      · rw [liveV_remove_bv]
    have forward (u w : Vertex φ) (hu : u ∈ S) (hw : w ∈ S)
        (he : vertexEdge φ u w) : FirstPlayerWins (Gphi φ) (remove S u w) := by
      rcases he with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
        ⟨j, i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
        ⟨j, i, hi, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact endgame_central_wins S h hb hv hlt
      · exact endgame_clause_wins S h hb hv hlt j
      · rw [remove_swap]
        exact endgame_bsmall_wins S h hb hv j hw (.a j) (Or.inl rfl)
      · apply reply_bv _ (h.remove_bv j i)
        · rw [liveB_remove_bv]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        · rw [liveV_remove_bv]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      · apply reply_v _ (h.remove_vt i)
        · rw [liveB_remove_vt]
        · rw [liveV_remove_vt]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · apply reply_v _ (h.remove_vf i hu)
        · rw [liveB_remove_vf]
        · rw [liveV_remove_vf]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · exact endgame_bsmall_wins S h hb hv j hu (.f i) (Or.inr ⟨i, rfl⟩)
      · exact False.elim (h.noY i hw)
      · exact False.elim (h.noY i hu)
    intro hw
    obtain ⟨u, hu, w, hw, he, hlose⟩ := (winning_iff_move _ _).mp hw
    apply hlose
    rcases ((gphi_adj u w).mp he).2 with he | he
    · exact forward u w hu hw he
    · rw [remove_swap]; exact forward w u hw hu he

theorem satisfied_endgame {φ : PosCNF} (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (hs : PosCNF.AllSatisfied φ (trueVars S)) (hm : φ.m % 2 = 1)
    (hr : (liveV S).card = φ.m) (hk : liveY S = ∅) :
    FirstPlayerWins (Gphi φ) S := by
  have h := regular_invariant S hS
  have hE : EndgamePosition S := by
    refine ⟨regular_protected S h, h.s_mem, h.t_mem, ?_, ?_⟩
    · intro i hi
      have hm : i ∈ liveY S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [hk] at hm
    · intro j _
      obtain ⟨i, hi, hT⟩ := hs j
      have hT' := (Finset.mem_filter.mp hT).2
      exact ⟨i, hi, hT'.2, hT'.1⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (liveV S).card by omega)
  have hiv : Vtx.v i ∈ S := (Finset.mem_filter.mp hi).2
  have hcv := Finset.card_erase_add_one hi
  apply (winning_iff_move _ _).mpr
  refine ⟨_, hiv, _, h.vt_mem i hiv, adjacent_vt i, ?_⟩
  apply endgame_losing _ (hE.remove_vt i)
  · rw [liveB_remove_vt, liveB_regular S h, Finset.card_univ, Fintype.card_fin]; exact hm
  · rw [liveV_remove_vt]; omega
  · rw [liveV_remove_vt, liveB_remove_vt, liveB_regular S h,
      Finset.card_univ, Fintype.card_fin]; omega

theorem regular_wait_choice {φ : PosCNF} (S : Finset (Vertex φ))
    (hS : VertexReachable φ S) (_hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card)
    (hb : (liveV S).card ≤ φ.m + (liveY S).card)
    (hp : ((liveV S).card + (liveY S).card) % 2 = 1)
    (hend : ¬ ((liveV S).card = φ.m ∧ liveY S = ∅)) :
    ∃ u ∈ S, ∃ w ∈ S, (Gphi φ).Adj u w ∧ vertexRegular u w ∧
      φ.m ≤ (liveV (remove S u w)).card ∧
      0 < (liveY (remove S u w)).card ∧
      (liveV (remove S u w)).card < φ.m + (liveY (remove S u w)).card := by
  have h := regular_invariant S hS
  by_cases hgt : φ.m < (liveV S).card
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (liveV S).card by omega)
    have hiv := (Finset.mem_filter.mp hi).2
    have hc := Finset.card_erase_add_one hi
    have hy : liveY (remove S (.v i) (.ti i)) = liveY S := by ext j; simp [liveY]
    refine ⟨_, hiv, _, h.vt_mem i hiv, adjacent_vt i,
      Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rw [liveV_remove_vt, hy]; omega
  · have hreq : (liveV S).card = φ.m := by omega
    have hk : liveY S ≠ ∅ := fun hz => hend ⟨hreq, hz⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hk
    have hiy := (Finset.mem_filter.mp hi).2
    have hc := Finset.card_erase_add_one hi
    have hy : liveY (remove S (.y i) (.z i)) = (liveY S).erase i := by
      ext j; simp [liveY] <;> tauto
    have hv : liveV (remove S (.y i) (.z i)) = liveV S := by ext j; simp [liveV]
    refine ⟨_, hiy, _, (h.yz_mem i).mp hiy, (adj_y i _).mpr (Or.inr rfl),
      Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
    rw [hy, hv]; omega

theorem satisfied_phase {φ : PosCNF} (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (hs : PosCNF.AllSatisfied φ (trueVars S)) (hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card)
    (hb : (liveV S).card ≤ φ.m + (liveY S).card)
    (hp : ((liveV S).card + (liveY S).card) % 2 = 1) : FirstPlayerWins (Gphi φ) S := by
  generalize hn : (liveV S).card + (liveY S).card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hend : (liveV S).card = φ.m ∧ liveY S = ∅
    · exact satisfied_endgame S hS hs hm hend.1 hend.2
    obtain ⟨u, hu, w, hw, he, hreg, hrD, hkD, hbD⟩ :=
      regular_wait_choice S hS hm hr hb hp hend
    let D := remove S u w
    change φ.m ≤ (liveV D).card at hrD
    change 0 < (liveY D).card at hkD
    change (liveV D).card < φ.m + (liveY D).card at hbD
    have hD : VertexReachable φ D := VertexReachable.step' hS hu hw he hreg
    have heff : RegularEffect S D := regular_effect S hS u w hu hw hreg
    have hsat := effect_satisfied heff hs
    have hcount := effect_counts heff
    have hsum : (liveV D).card + (liveY D).card + 1 = n := by rcases hcount with h | h <;> omega
    apply (winning_iff_move _ _).mpr
    refine ⟨u, hu, w, hw, he, ?_⟩
    intro hwin
    obtain ⟨x, hx, z, hz, hxe, hlose⟩ := (winning_iff_move _ _).mp hwin
    apply hlose
    by_cases hxreg : vertexRegular x z
    · let E := remove D x z
      have hE : VertexReachable φ E := VertexReachable.step' hD hx hz hxe hxreg
      have hEI := regular_invariant E hE
      have heffE : RegularEffect D E := regular_effect D hD x z hx hz hxreg
      have hsatE := effect_satisfied heffE hsat
      have hcountE := effect_counts heffE
      by_cases hrE : φ.m ≤ (liveV E).card
      · apply ih ((liveV E).card + (liveY E).card)
          (by rcases hcountE with h | h <;> omega) E hE hsatE hrE
        · rcases hcountE with h | h <;> omega
        · rcases hcountE with h | h <;> omega
        · rfl
      · apply central_reply_wins E (regular_protected E hEI) hEI.s_mem hEI.t_mem
        · rcases hcountE with h | h <;> omega
        · rw [liveB_regular E hEI, Finset.card_univ, Fintype.card_fin]
          rcases hcountE with h | h <;> omega
    · apply regular_deviation_wins D hD hm hrD hkD x z hx hz hxe hxreg
      rintro ⟨j, _, hj⟩
      obtain ⟨i, hi, hiT⟩ := hsat j
      exact hj i hi (Finset.mem_filter.mp hiT).2.2

theorem true_simulation {φ : PosCNF} (hm : φ.m % 2 = 1)
    (S : Finset (Vertex φ)) (hS : VertexReachable φ S)
    (hf : TW φ (pending S) (trueVars S) true)
    (hr : φ.m + 2 * (pending S).card + 2 ≤ (liveV S).card)
    (hb : (liveV S).card ≤ φ.m + (liveY S).card)
    (hp : ((liveV S).card + (liveY S).card) % 2 = 1) :
    FirstPlayerWins (Gphi φ) S := by
  generalize hn : (pending S).card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hsat : PosCNF.AllSatisfied φ (trueVars S)
    · exact satisfied_phase S hS hsat hm (by omega) hb hp
    have hne : pending S ≠ ∅ := by
      intro hempty
      rw [hempty, cnf_empty] at hf
      exact hsat hf
    obtain ⟨i, hi, hfi⟩ := (cnf_true φ _ _ hne).mp hf
    have hiv : Vtx.v (vIdx φ.m i) ∈ S := (Finset.mem_filter.mp hi).2
    have hInv := regular_invariant S hS
    have hif := regular_vf S hS i hiv
    let D := remove S (.v (vIdx φ.m i)) (.ti (vIdx φ.m i))
    have hreg : vertexRegular (.v (vIdx φ.m i)) (.ti (vIdx φ.m i)) :=
      Or.inl ⟨vIdx φ.m i, Or.inl ⟨rfl, rfl⟩⟩
    have hD : VertexReachable φ D :=
      VertexReachable.step' hS hiv (hInv.vt_mem _ hiv) (adjacent_vt _) hreg
    have hUD : pending D = (pending S).erase i := pending_true_move S i
    have hTD : trueVars D = insert i (trueVars S) := trueVars_true_move S i hif
    have hcnfD : TW φ (pending D) (trueVars D) false := by rwa [hUD, hTD]
    have huc : (pending D).card + 1 = (pending S).card := by
      rw [hUD]; exact Finset.card_erase_add_one hi
    have hvc : (liveV D).card + 1 = (liveV S).card := by
      rw [liveV_remove_vt]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩)
    have hyc : (liveY D).card = (liveY S).card := by
      congr 1; ext j; simp [D, liveY]
    apply (winning_iff_move _ _).mpr
    refine ⟨_, hiv, _, hInv.vt_mem _ hiv, adjacent_vt _, ?_⟩
    intro hw
    obtain ⟨x, hx, z, hz, hxe, hlose⟩ := (winning_iff_move _ D).mp hw
    apply hlose
    by_cases hxreg : vertexRegular x z
    · let E := remove D x z
      have hE : VertexReachable φ E := VertexReachable.step' hD hx hz hxe hxreg
      have heff : RegularEffect D E := regular_effect D hD x z hx hz hxreg
      have hcnfE := true_after_regular heff hcnfD
      have hle := effect_pending_le heff
      have hcounts := effect_counts heff
      apply ih (pending E).card (by omega) E hE hcnfE
      · rcases hcounts with h | h <;> omega
      · rcases hcounts with h | h <;> omega
      · rcases hcounts with h | h <;> omega
      · rfl
    · apply regular_deviation_wins D hD hm (by omega) (by omega) x z hx hz hxe hxreg
      rintro ⟨j, _, hj⟩
      obtain ⟨k, hk, hkf⟩ := cnf_winning_no_exhausted D hD false hcnfD j
      exact hj k hk hkf

theorem claim10_main (φ : PosCNF) (hm : Odd φ.m) (hT : posCNF φ) :
    FirstPlayerWins (Gphi φ) Finset.univ := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  apply true_simulation hm' Finset.univ ReachableByAP.start
  · rwa [← init_tw]
  · rw [init_pending, init_liveV, Finset.card_univ, Fintype.card_fin]; unfold Rc; omega
  · rw [init_liveV, init_liveY]; unfold Rc Kc; omega
  · rw [init_liveV, init_liveY]; unfold Rc Kc; omega

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

theorem solution (φ : PosCNF) (hm : Odd φ.m) (hT : posCNF φ) :
    FirstPlayerWins (Gphi φ) Finset.univ :=
  CombAux.claim10_main φ hm hT
