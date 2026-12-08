-- Prove2me | solution 1 for SymmetricDepthHierarchy.ConstantDepth.bipartite_partition_identity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:16:04.015255+00:00
-- url     : https://prove2.me/submissions/d6c2541d-9e55-481e-9b4d-f7a93171a581

import Mathlib
import Definitions.hex_9a.hex_ea.Def_SymmetricDepthHierarchy_ConstantDepth_CFI

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SDB21
open SymmetricDepthHierarchy.ConstantDepth

section generic
variable {V : Type} [Fintype V] [DecidableEq V] {X : Type} [Fintype X] [DecidableEq X]
  (G : SimpleGraph V) (H : SimpleGraph X)

/-- The admissible maps: every edge goes to an equal pair or an edge of `H`. -/
def Adm (φ : V → X) : Prop := ∀ u v, G.Adj u v → φ u = φ v ∨ H.Adj (φ u) (φ v)

/-- The "equality" subgraph of `G` for a map `φ`. -/
def Geq (φ : V → X) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ φ u = φ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma reach_eq {φ : V → X} {u v : V} (h : (Geq G φ).Reachable u v) : φ u = φ v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans hab.2

def qP (P : Finpartition (Finset.univ : Finset V)) (v : V) : {R // R ∈ P.parts} :=
  ⟨P.part v, P.part_mem.2 (Finset.mem_univ v)⟩

lemma qP_eq_iff (P : Finpartition (Finset.univ : Finset V)) (u v : V) :
    qP P u = qP P v ↔ P.part u = P.part v := by
  simp [qP, Subtype.ext_iff]

lemma mem_part_iff (P : Finpartition (Finset.univ : Finset V)) (u v : V) :
    v ∈ P.part u ↔ P.part v = P.part u := by
  constructor
  · intro h; exact P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u)) h
  · intro h; rw [← h]; exact P.mem_part (Finset.mem_univ v)

lemma quot_adj (P : Finpartition (Finset.univ : Finset V)) {u v : V} (h : G.Adj u v)
    (hne : P.part u ≠ P.part v) : (quotientGraph G P).Adj (qP P u) (qP P v) := by
  unfold quotientGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun e => hne ((qP_eq_iff P u v).mp e), Or.inl ⟨fun e => hne ((qP_eq_iff P u v).mp e), u,
    P.mem_part (Finset.mem_univ u), v, P.mem_part (Finset.mem_univ v), h⟩⟩

def Psi (x : Σ P : {P // P ∈ connectedPartitions G}, (quotientGraph G P.1 →g H)) : V → X :=
  fun v => x.2 (qP x.1.1 v)

lemma Psi_adm (x : Σ P : {P // P ∈ connectedPartitions G}, (quotientGraph G P.1 →g H)) :
    Adm G H (Psi G H x) := by
  intro u v h
  by_cases he : x.1.1.part u = x.1.1.part v
  · left; unfold Psi; rw [(qP_eq_iff _ u v).mpr he]
  · right; exact x.2.map_rel (quot_adj G x.1.1 h he)

lemma Psi_char (x : Σ P : {P // P ∈ connectedPartitions G}, (quotientGraph G P.1 →g H))
    (u v : V) : v ∈ x.1.1.part u ↔ (Geq G (Psi G H x)).Reachable u v := by
  obtain ⟨⟨P, hP⟩, g⟩ := x
  constructor
  · intro hv
    have hR : P.part u ∈ P.parts := P.part_mem.2 (Finset.mem_univ u)
    have hP2 := hP
    simp only [connectedPartitions, Finset.mem_filter] at hP2
    have hconn := hP2.2 _ hR
    have hu : u ∈ P.part u := P.mem_part (Finset.mem_univ u)
    have hr := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    let f : (G.induce (P.part u : Set V)) →g Geq G (Psi G H ⟨⟨P, hP⟩, g⟩) :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b hab
          refine ⟨hab, ?_⟩
          unfold Psi
          congr 1
          rw [qP_eq_iff, (mem_part_iff P u a).mp a.2, (mem_part_iff P u b).mp b.2] }
    exact hr.map f
  · intro h
    rw [mem_part_iff]
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hab ih =>
      rename_i b c _
      rw [← ih]
      by_contra hne
      have := g.map_rel (quot_adj G P hab.1 (Ne.symm hne))
      have e : g (qP P b) = g (qP P c) := hab.2
      rw [e] at this
      exact H.loopless.irrefl _ this

lemma Psi_inj : Function.Injective (Psi G H) := by
  intro x y hxy
  have hpart : ∀ u, x.1.1.part u = y.1.1.part u := by
    intro u; ext v
    rw [Psi_char G H x, Psi_char G H y, hxy]
  obtain ⟨⟨P, hP⟩, g⟩ := x
  obtain ⟨⟨P', hP'⟩, g'⟩ := y
  have hPP : P = P' := by
    apply Finpartition.ext
    ext R
    constructor
    · intro hR
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hR
      rw [← P.part_eq_of_mem hR hv]
      simp only at hpart
      rw [hpart v]; exact P'.part_mem.2 (Finset.mem_univ v)
    · intro hR
      obtain ⟨v, hv⟩ := P'.nonempty_of_mem_parts hR
      rw [← P'.part_eq_of_mem hR hv]
      simp only at hpart
      rw [← hpart v]; exact P.part_mem.2 (Finset.mem_univ v)
  subst hPP
  have hgg : g = g' := by
    ext R
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts R.2
    have hq : qP P v = R := Subtype.ext (P.part_eq_of_mem R.2 hv)
    have := congrFun hxy v
    unfold Psi at this
    simp only at this
    rw [← hq]; exact this
  subst hgg
  rfl

lemma Psi_surj (φ : V → X) (hφ : Adm G H φ) :
    ∃ x, Psi G H x = φ := by
  classical
  let s := (Geq G φ).reachableSetoid
  let P : Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid s
  have hmem : ∀ a b, b ∈ P.part a ↔ (Geq G φ).Reachable a b := fun a b =>
    Finpartition.mem_part_ofSetoid_iff_rel
  have hP : P ∈ connectedPartitions G := by
    unfold connectedPartitions
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun R hR => ?_⟩
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hR
    rw [← P.part_eq_of_mem hR hv]
    have hset : ((P.part v : Finset V) : Set V) = ((Geq G φ).connectedComponentMk v).supp := by
      ext b
      rw [Finset.mem_coe, hmem, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hset]
    have hc := ((Geq G φ).connectedComponentMk v).maximal_connected_induce_supp.prop
    exact hc.mono (by intro a b h; exact h.1)
  have hne : ∀ R : {R // R ∈ P.parts}, R.1.Nonempty := fun R => P.nonempty_of_mem_parts R.2
  let gf : {R // R ∈ P.parts} → X := fun R => φ (hne R).choose
  have hgf : ∀ (R : {R // R ∈ P.parts}) a, a ∈ R.1 → gf R = φ a := by
    intro R a ha
    have hc := (hne R).choose_spec
    have h1 : P.part a = R.1 := P.part_eq_of_mem R.2 ha
    have hc' : (hne R).choose ∈ P.part a := by rw [h1]; exact hc
    rw [hmem] at hc'
    exact (reach_eq G hc').symm
  let g : quotientGraph G P →g H :=
    { toFun := gf
      map_rel' := by
        intro R S hRS
        unfold quotientGraph at hRS
        rw [SimpleGraph.fromRel_adj] at hRS
        obtain ⟨hne', hrel⟩ := hRS
        have key : ∀ (R S : {R // R ∈ P.parts}), R ≠ S → ∀ a ∈ R.1, ∀ b ∈ S.1, G.Adj a b →
            H.Adj (gf R) (gf S) := by
          intro R S hRS a ha b hb hab
          rw [hgf R a ha, hgf S b hb]
          rcases hφ a b hab with he | he
          · exfalso; apply hRS
            apply Subtype.ext
            rw [← P.part_eq_of_mem R.2 ha, ← P.part_eq_of_mem S.2 hb]
            rw [← mem_part_iff, hmem]
            exact (SimpleGraph.Adj.reachable (G := Geq G φ) ⟨hab, he⟩).symm
          · exact he
        rcases hrel with ⟨-, a, ha, b, hb, hab⟩ | ⟨-, a, ha, b, hb, hab⟩
        · exact key R S hne' a ha b hb hab
        · exact (key S R (Ne.symm hne') a ha b hb hab).symm }
  refine ⟨⟨⟨P, hP⟩, g⟩, funext fun v => ?_⟩
  show gf (qP P v) = φ v
  exact hgf _ v (P.mem_part (Finset.mem_univ v))

instance (P : Finpartition (Finset.univ : Finset V)) : Finite (quotientGraph G P →g H) :=
  Finite.of_injective (fun f : quotientGraph G P →g H => (f : {R // R ∈ P.parts} → X))
    (fun f g h => RelHom.ext (congrFun h))

theorem generic :
    Nat.card {φ : V → X // Adm G H φ} =
      ∑ P ∈ connectedPartitions G, homCount (quotientGraph G P) H := by
  have e : (Σ P : {P // P ∈ connectedPartitions G}, (quotientGraph G P.1 →g H)) ≃
      {φ : V → X // Adm G H φ} :=
    Equiv.ofBijective (fun x => ⟨Psi G H x, Psi_adm G H x⟩)
      ⟨fun x y h => Psi_inj G H (congrArg Subtype.val h),
       fun ⟨φ, hφ⟩ => by
        obtain ⟨x, hx⟩ := Psi_surj G H φ hφ
        exact ⟨x, Subtype.ext hx⟩⟩
  rw [← Nat.card_congr e, Nat.card_sigma]
  unfold homCount
  exact Finset.sum_coe_sort (connectedPartitions G) (fun P => Nat.card (quotientGraph G P →g H))

end generic


lemma graph_adj (F : BipGraph) (u v : F.L ⊕ F.R) : F.graph.Adj u v ↔
    (∃ a b, u = Sum.inl a ∧ v = Sum.inr b ∧ F.adj a b) ∨
    (∃ a b, u = Sum.inr b ∧ v = Sum.inl a ∧ F.adj a b) := by
  unfold BipGraph.graph
  rw [SimpleGraph.fromRel_adj]
  rcases u with a | b <;> rcases v with a' | b' <;> simp

end SDB21

open SymmetricDepthHierarchy.ConstantDepth

theorem solution (F : BipGraph) {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) :
    BipGraph.hombip F (BipGraph.lift H) =
      ∑ P ∈ connectedPartitions F.graph, homCount (quotientGraph F.graph P) H := by
  rw [← SDB21.generic F.graph H]
  unfold BipGraph.hombip
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨Sum.elim f.1.1 f.1.2, by
        intro u v h
        rcases (SDB21.graph_adj F u v).mp h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
        · exact f.2 a b hab
        · rcases f.2 a b hab with e | e
          · exact Or.inl e.symm
          · exact Or.inr e.symm⟩
      invFun := fun φ => ⟨(φ.1 ∘ Sum.inl, φ.1 ∘ Sum.inr), by
        intro a b hab
        exact φ.2 (Sum.inl a) (Sum.inr b)
          ((SDB21.graph_adj F _ _).mpr (Or.inl ⟨a, b, rfl, rfl, hab⟩))⟩
      left_inv := fun f => by rfl
      right_inv := fun φ => by
        apply Subtype.ext
        funext u
        rcases u with a | b <;> rfl }
