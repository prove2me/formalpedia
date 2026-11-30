-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.polymer_threshold_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:23.770475+00:00
-- url     : https://prove2.me/submissions/56b1cf38-f147-4b46-a442-9e4c23605ced

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators

namespace SPE_TP
open SharpPauliEntanglement.Exact

variable {V : Type}

/-- Adjacency inside a vertex set. -/
def RelIn (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop := a ∈ C ∧ b ∈ C ∧ G.Adj a b

theorem relIn_symm (G : SimpleGraph V) (C : Finset V) {a b : V} (h : RelIn G C a b) :
    RelIn G C b a := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem rtg_symm (G : SimpleGraph V) (C : Finset V) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G C) b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (relIn_symm G C hbc) ih

theorem rtg_mono (G : SimpleGraph V) {C D : Finset V} (hCD : C ⊆ D) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G D) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hCD h.1, hCD h.2.1, h.2.2⟩) _ _ h

theorem preconnected_iff (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).Preconnected ↔
      ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  constructor
  · intro h v hv w hw
    have hr := h ⟨v, hv⟩ ⟨w, hw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (fun x : (C : Set V) => (x : V))
      (p := RelIn G C) (fun a b hab => ⟨a.2, b.2, by simpa using hab⟩) _ _ hr
    simpa using this
  · intro h x y
    have hr := h x.1 x.2 y.1 y.2
    have key : ∀ w, Relation.ReflTransGen (RelIn G C) x.1 w → ∀ hw : w ∈ C,
        (G.induce (C : Set V)).Reachable x ⟨w, hw⟩ := by
      intro w hxw
      induction hxw with
      | refl => intro hw; exact SimpleGraph.Reachable.refl _
      | tail _ hbc ih =>
        intro hw
        refine (ih hbc.1).trans ?_
        exact SimpleGraph.Adj.reachable (by simpa using hbc.2.2)
    exact key y.1 hr y.2

theorem mem_components_iff (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) :
    C ∈ components G U ↔ C ⊆ U ∧ C.Nonempty ∧
      (∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w) ∧
      (∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C) := by
  unfold components ConnectedSet
  simp only [Finset.mem_filter, Finset.mem_powerset, preconnected_iff]
  tauto

/-- reachability within `U`. -/
def compOf (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => Relation.ReflTransGen (RelIn G U) v w)

theorem rtg_in_comp (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (w : V)
    (h : Relation.ReflTransGen (RelIn G U) v w) (hv : v ∈ U) :
    Relation.ReflTransGen (RelIn G (compOf G U v)) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hvb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_, hbc.2.2⟩
    · exact Finset.mem_filter.2 ⟨hbc.1, hvb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1, hvb.tail hbc⟩

theorem compOf_mem (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (hv : v ∈ U) :
    compOf G U v ∈ components G U := by
  rw [mem_components_iff]
  refine ⟨Finset.filter_subset _ _, ⟨v, Finset.mem_filter.2 ⟨hv, .refl⟩⟩, ?_, ?_⟩
  · intro a ha b hb
    have ha' := rtg_in_comp G U v a (Finset.mem_filter.1 ha).2 hv
    have hb' := rtg_in_comp G U v b (Finset.mem_filter.1 hb).2 hv
    exact (rtg_symm G _ ha').trans hb'
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hj, hi'.2.tail ⟨hi'.1, hj, hij⟩⟩

theorem eq_compOf (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) (hC : C ∈ components G U)
    (v : V) (hv : v ∈ C) : C = compOf G U v := by
  rw [mem_components_iff] at hC
  obtain ⟨hCU, -, hconn, hclosed⟩ := hC
  ext w
  constructor
  · intro hw
    exact Finset.mem_filter.2 ⟨hCU hw, rtg_mono G hCU (hconn v hv w hw)⟩
  · intro hw
    have key : ∀ x, Relation.ReflTransGen (RelIn G U) v x → x ∈ C := by
      intro x hx
      induction hx with
      | refl => exact hv
      | tail _ hbc ih => exact hclosed _ ih _ hbc.2.1 hbc.2.2
    exact key w (Finset.mem_filter.1 hw).2

theorem comp_eq_of_mem (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (v : V) (hvC : v ∈ C) (hvD : v ∈ D) :
    C = D := by
  rw [eq_compOf G U C hC v hvC, eq_compOf G U D hD v hvD]

theorem comp_subset (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C ⊆ U := ((mem_components_iff G U C).1 hC).1

theorem comp_nonempty (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := ((mem_components_iff G U C).1 hC).2.1

theorem biUnion_components (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    (components G U).biUnion id = U := by
  ext v
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨C, hC, hv⟩; exact comp_subset G hC hv
  · intro hv
    exact ⟨compOf G U v, compOf_mem G U v hv, Finset.mem_filter.2 ⟨hv, .refl⟩⟩

theorem components_pairwiseDisjoint (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    ((components G U : Set (Finset V))).PairwiseDisjoint id := by
  intro C hC D hD hne
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro v hvC hvD
  exact hne (comp_eq_of_mem G U C D hC hD v hvC hvD)

theorem components_compatible (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (hne : C ≠ D) : compatible G C D := by
  refine ⟨components_pairwiseDisjoint G U hC hD hne, ?_⟩
  intro i hi j hj hij
  have hclosed := ((mem_components_iff G U C).1 hC).2.2.2
  have hjC := hclosed i hi j (comp_subset G hD hj) hij
  exact hne (comp_eq_of_mem G U C D hC hD j hjC hj)

theorem connectedSet_iff (G : SimpleGraph V) (C : Finset V) :
    ConnectedSet G C ↔ C.Nonempty ∧ ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  unfold ConnectedSet; rw [preconnected_iff]

theorem components_mem_families (G : SimpleGraph V) [DecidableEq V] (S U : Finset V)
    (hU : U ⊆ S) : components G U ∈ polymerFamilies G S := by
  unfold polymerFamilies
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, fun C hC D hD hne => components_compatible G U C D hC hD hne⟩
  intro C hC
  rw [Finset.mem_filter, Finset.mem_powerset]
  have h := (mem_components_iff G U C).1 hC
  exact ⟨h.1.trans hU, (connectedSet_iff G C).2 ⟨h.2.1, h.2.2.1⟩⟩

theorem components_of_family (G : SimpleGraph V) [DecidableEq V] (S : Finset V)
    (Γ : Finset (Finset V)) (hΓ : Γ ∈ polymerFamilies G S) :
    components G (Γ.biUnion id) = Γ := by
  unfold polymerFamilies at hΓ
  rw [Finset.mem_filter, Finset.mem_powerset] at hΓ
  obtain ⟨hsub, hcompat⟩ := hΓ
  have hconn : ∀ γ ∈ Γ, ConnectedSet G γ := fun γ hγ => (Finset.mem_filter.1 (hsub hγ)).2
  have hmem : ∀ γ ∈ Γ, γ ∈ components G (Γ.biUnion id) := by
    intro γ hγ
    rw [mem_components_iff]
    obtain ⟨hne, hc⟩ := (connectedSet_iff G γ).1 (hconn γ hγ)
    refine ⟨fun v hv => Finset.mem_biUnion.2 ⟨γ, hγ, hv⟩, hne, hc, ?_⟩
    intro i hi j hj hij
    obtain ⟨γ', hγ', hjγ'⟩ := Finset.mem_biUnion.1 hj
    by_contra hjγ
    have hneq : γ ≠ γ' := by rintro rfl; exact hjγ hjγ'
    exact (hcompat γ hγ γ' hγ' hneq).2 i hi j hjγ' hij
  ext C
  constructor
  · intro hC
    obtain ⟨v, hv⟩ := comp_nonempty G hC
    obtain ⟨γ, hγ, hvγ⟩ := Finset.mem_biUnion.1 (comp_subset G hC hv)
    rw [comp_eq_of_mem G _ C γ hC (hmem γ hγ) v hv hvγ]
    exact hγ
  · exact hmem C

/-- With `A ≤ G`, the red weight factorizes over the components of `G[U]`. -/
theorem redWeight_factor (G A : SimpleGraph V) [DecidableEq V] (hred : A ≤ G) (Δ : ℕ)
    (U : Finset V) :
    redWeight A Δ U = ∏ γ ∈ components G U, redWeight A Δ γ := by
  unfold redWeight
  have hEq : components A U = (components G U).biUnion (fun γ => components A γ) := by
    ext C
    rw [Finset.mem_biUnion]
    constructor
    · intro hC
      obtain ⟨v, hv⟩ := comp_nonempty A hC
      have hCU := comp_subset A hC
      refine ⟨compOf G U v, compOf_mem G U v (hCU hv), ?_⟩
      have hA := (mem_components_iff A U C).1 hC
      have hsub : C ⊆ compOf G U v := by
        intro w hw
        refine Finset.mem_filter.2 ⟨hCU hw, ?_⟩
        have := hA.2.2.1 v hv w hw
        exact Relation.ReflTransGen.mono
          (fun _ _ h => ⟨hCU h.1, hCU h.2.1, hred h.2.2⟩) _ _ this
      rw [mem_components_iff]
      exact ⟨hsub, hA.2.1, hA.2.2.1, fun i hi j hj hij => hA.2.2.2 i hi j
        (comp_subset G (compOf_mem G U v (hCU hv)) hj) hij⟩
    · rintro ⟨γ, hγ, hC⟩
      have hA := (mem_components_iff A γ C).1 hC
      have hG := (mem_components_iff G U γ).1 hγ
      rw [mem_components_iff]
      refine ⟨hA.1.trans hG.1, hA.2.1, hA.2.2.1, ?_⟩
      intro i hi j hj hij
      exact hA.2.2.2 i hi j (hG.2.2.2 i (hA.1 hi) j hj (hred hij)) hij
  rw [hEq, Finset.prod_biUnion]
  intro γ hγ γ' hγ' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro C hC hC'
  obtain ⟨v, hv⟩ := comp_nonempty A hC
  have hdis := components_pairwiseDisjoint G U hγ hγ' hne
  rw [Function.onFun, id, id, Finset.disjoint_left] at hdis
  exact hdis (comp_subset A hC hv) (comp_subset A hC' hv)

theorem term_eq (G A : SimpleGraph V) [DecidableEq V] (hred : A ≤ G) (Δ : ℕ) (s : ℝ)
    (U : Finset V) :
    (-1 : ℝ) ^ (components G U).card * s ^ U.card * redWeight A Δ U =
      ∏ γ ∈ components G U, -(s ^ γ.card * redWeight A Δ γ) := by
  have hcard : U.card = ∑ γ ∈ components G U, γ.card := by
    conv_lhs => rw [← biUnion_components G U]
    rw [Finset.card_biUnion (fun C hC D hD hne => components_pairwiseDisjoint G U hC hD hne)]
    rfl
  rw [redWeight_factor G A hred Δ U, hcard, ← Finset.prod_pow_eq_pow_sum]
  have h1 : ∀ γ ∈ components G U, -(s ^ γ.card * redWeight A Δ γ) =
      (-1 : ℝ) * (s ^ γ.card * redWeight A Δ γ) := fun _ _ => by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const]
  ring

theorem families_sub (G : SimpleGraph V) [DecidableEq V] (S : Finset V)
    (Γ : Finset (Finset V)) (hΓ : Γ ∈ polymerFamilies G S) : Γ.biUnion id ⊆ S := by
  unfold polymerFamilies at hΓ
  rw [Finset.mem_filter, Finset.mem_powerset] at hΓ
  intro v hv
  obtain ⟨γ, hγ, hvγ⟩ := Finset.mem_biUnion.1 hv
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 (hΓ.1 hγ)).1 hvγ

theorem identity_generic (G A : SimpleGraph V) [DecidableEq V] (hred : A ≤ G)
    (Δ : ℕ) (s : ℝ) (S : Finset V) :
    polymerPolynomial G (fun γ => s ^ γ.card * redWeight A Δ γ) S =
      weightedPolynomial G A Δ S s := by
  unfold polymerPolynomial weightedPolynomial
  refine Finset.sum_nbij' (fun Γ => Γ.biUnion id) (components G) ?_ ?_ ?_ ?_ ?_
  · intro Γ hΓ
    exact Finset.mem_powerset.2 (families_sub G S Γ hΓ)
  · intro U hU
    exact components_mem_families G S U (Finset.mem_powerset.1 hU)
  · intro Γ hΓ
    exact components_of_family G S Γ hΓ
  · intro U _
    exact biUnion_components G U
  · intro Γ hΓ
    rw [term_eq G A hred Δ s, components_of_family G S Γ hΓ]

end SPE_TP

open SharpPauliEntanglement.Exact SPE_TP

theorem solution {m : ℕ} (G A : SimpleGraph (Fin m)) (hred : A ≤ G)
    (Δ : ℕ) (s : ℝ) (S : Finset (Fin m)) :
    polymerPolynomial G (fun γ => s ^ γ.card * redWeight A Δ γ) S =
      weightedPolynomial G A Δ S s :=
  @identity_generic _ G A _ hred Δ s S
