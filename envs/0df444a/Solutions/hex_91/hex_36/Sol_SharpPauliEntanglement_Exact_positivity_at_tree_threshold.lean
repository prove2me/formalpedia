-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.positivity_at_tree_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:31.524272+00:00
-- url     : https://prove2.me/submissions/6727dc53-9933-419c-af30-d1a81e670437

import Theorems.hex_7d.hex_91.Thm_SharpPauliEntanglement_Exact_colored_tree_sum_bound
import Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators

namespace SPE_PQ
open SharpPauliEntanglement.Exact

variable {V : Type}

theorem reach_closed {H : SimpleGraph V} (P : V → Prop)
    (hP : ∀ a b, H.Adj a b → P a → P b) {a b : V} (h : H.Reachable a b) (ha : P a) : P b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hP _ _ hadj ha)

/-- Inside a connected set, a property closed under adjacency spreads from one point. -/
theorem conn_closed {G : SimpleGraph V} {C : Finset V} (hC : ConnectedSet G C)
    (P : V → Prop) (hP : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → P a → P b) {x : V} (hx : x ∈ C)
    (hPx : P x) : ∀ y ∈ C, P y := by
  intro y hy
  have := reach_closed (H := G.induce (C : Set V)) (fun z => P z.1)
    (fun a b hab ha => hP a.1 a.2 b.1 b.2 hab ha) (hC.2 ⟨x, hx⟩ ⟨y, hy⟩) hPx
  exact this

theorem induce_congr {G₁ G₂ : SimpleGraph V} {U : Finset V}
    (h : ∀ i ∈ U, ∀ j ∈ U, (G₁.Adj i j ↔ G₂.Adj i j)) :
    G₁.induce (U : Set V) = G₂.induce (U : Set V) := by
  ext a b
  simp only [SimpleGraph.induce_adj]
  exact h _ a.2 _ b.2

theorem connectedSet_congr {G₁ G₂ : SimpleGraph V} {U : Finset V}
    (h : ∀ i ∈ U, ∀ j ∈ U, (G₁.Adj i j ↔ G₂.Adj i j)) :
    ConnectedSet G₁ U ↔ ConnectedSet G₂ U := by
  unfold ConnectedSet
  rw [induce_congr h]

theorem components_congr [DecidableEq V] {G₁ G₂ : SimpleGraph V} {U : Finset V}
    (h : ∀ i ∈ U, ∀ j ∈ U, (G₁.Adj i j ↔ G₂.Adj i j)) :
    components G₁ U = components G₂ U := by
  unfold components
  apply Finset.filter_congr
  intro C hC
  have hCU := Finset.mem_powerset.1 hC
  rw [connectedSet_congr (fun i hi j hj => h i (hCU hi) j (hCU hj))]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi j hj hij => h2 i hi j hj ((h i (hCU hi) j hj).2 hij)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi j hj hij => h2 i hi j hj ((h i (hCU hi) j hj).1 hij)⟩

theorem mem_components [DecidableEq V] {G : SimpleGraph V} {U C : Finset V} :
    C ∈ components G U ↔ C ⊆ U ∧ ConnectedSet G C ∧ ∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C := by
  unfold components
  simp [Finset.mem_filter, Finset.mem_powerset]

theorem components_of_connected [DecidableEq V] {G : SimpleGraph V} {γ : Finset V}
    (hγ : ConnectedSet G γ) : components G γ = {γ} := by
  ext C
  rw [mem_components, Finset.mem_singleton]
  constructor
  · rintro ⟨hCU, hC, hcl⟩
    obtain ⟨x, hx⟩ := hC.1
    apply le_antisymm hCU
    intro y hy
    exact conn_closed hγ (fun z => z ∈ C) (fun a _ b hb hab ha => hcl a ha b hb hab)
      (hCU hx) hx y hy
  · rintro rfl
    exact ⟨le_rfl, hγ, fun i _ j hj _ => hj⟩

/-- Components of a union of two mutually non-adjacent disjoint sets. -/
theorem components_union [DecidableEq V] {G : SimpleGraph V} {γ W : Finset V}
    (hdisj : Disjoint γ W) (hna : ∀ i ∈ γ, ∀ j ∈ W, ¬ G.Adj i j) :
    components G (γ ∪ W) = components G γ ∪ components G W := by
  have hna' : ∀ i ∈ W, ∀ j ∈ γ, ¬ G.Adj i j := fun i hi j hj h => hna j hj i hi h.symm
  ext C
  rw [Finset.mem_union, mem_components, mem_components, mem_components]
  constructor
  · rintro ⟨hCU, hC, hcl⟩
    obtain ⟨x, hx⟩ := hC.1
    rcases Finset.mem_union.1 (hCU hx) with hxγ | hxW
    · left
      have hsub : C ⊆ γ := fun y hy =>
        conn_closed hC (fun z => z ∈ γ) (fun a _ b hb hab ha => by
          rcases Finset.mem_union.1 (hCU hb) with h | h
          · exact h
          · exact absurd hab (hna a ha b h)) hx hxγ y hy
      exact ⟨hsub, hC, fun i hi j hj hij => hcl i hi j (Finset.mem_union_left _ hj) hij⟩
    · right
      have hsub : C ⊆ W := fun y hy =>
        conn_closed hC (fun z => z ∈ W) (fun a _ b hb hab ha => by
          rcases Finset.mem_union.1 (hCU hb) with h | h
          · exact absurd hab (hna' a ha b h)
          · exact h) hx hxW y hy
      exact ⟨hsub, hC, fun i hi j hj hij => hcl i hi j (Finset.mem_union_right _ hj) hij⟩
  · rintro (⟨hCU, hC, hcl⟩ | ⟨hCU, hC, hcl⟩)
    · refine ⟨hCU.trans Finset.subset_union_left, hC, fun i hi j hj hij => ?_⟩
      rcases Finset.mem_union.1 hj with h | h
      · exact hcl i hi j h hij
      · exact absurd hij (hna i (hCU hi) j h)
    · refine ⟨hCU.trans Finset.subset_union_right, hC, fun i hi j hj hij => ?_⟩
      rcases Finset.mem_union.1 hj with h | h
      · exact absurd hij (hna' i (hCU hi) j h)
      · exact hcl i hi j h hij

theorem components_disjoint [DecidableEq V] {G₁ G₂ : SimpleGraph V} {γ W : Finset V}
    (hdisj : Disjoint γ W) : Disjoint (components G₁ γ) (components G₂ W) := by
  rw [Finset.disjoint_left]
  intro C h1 h2
  rw [mem_components] at h1 h2
  obtain ⟨x, hx⟩ := h1.2.1.1
  exact Finset.disjoint_left.1 hdisj (h1.1 hx) (h2.1 hx)

theorem redWeight_union [DecidableEq V] {A : SimpleGraph V} (Δ : ℕ) {γ W : Finset V}
    (hdisj : Disjoint γ W) (hna : ∀ i ∈ γ, ∀ j ∈ W, ¬ A.Adj i j) :
    redWeight A Δ (γ ∪ W) = redWeight A Δ γ * redWeight A Δ W := by
  unfold redWeight
  rw [components_union hdisj hna, Finset.prod_union (components_disjoint hdisj)]

theorem connectedSet_insert {G : SimpleGraph V} [DecidableEq V] {C : Finset V}
    (hC : ConnectedSet G C) {i j : V} (hi : i ∈ C) (hij : G.Adj i j) :
    ConnectedSet G (insert j C) := by
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  have hle : (C : Set V) ≤ ((insert j C : Finset V) : Set V) := by
    intro z hz; simp only [Finset.coe_insert, Set.mem_insert_iff]; right; exact hz
  let φ := SimpleGraph.induceHomOfLE G hle
  have hreach : ∀ a : ((insert j C : Finset V) : Set V),
      (G.induce ((insert j C : Finset V) : Set V)).Reachable ⟨i, by simp [hi]⟩ a := by
    rintro ⟨a, ha⟩
    have ha' : a = j ∨ a ∈ C := by simpa using ha
    rcases ha' with rfl | haC
    · exact SimpleGraph.Adj.reachable (by simpa using hij)
    · have := (hC.2 ⟨i, hi⟩ ⟨a, haC⟩).map φ.toHom
      exact this
  intro a b
  exact (hreach a).symm.trans (hreach b)

/-- Every vertex of `U` lies in a component of `G[U]`. -/
theorem exists_component [DecidableEq V] (G : SimpleGraph V) {U : Finset V} {v : V}
    (hv : v ∈ U) : ∃ C ∈ components G U, v ∈ C := by
  classical
  let F := U.powerset.filter (fun C => v ∈ C ∧ ConnectedSet G C)
  have hF : F.Nonempty := ⟨{v}, by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_singleton, true_and]
    refine ⟨hv, Finset.singleton_nonempty _, ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have : a = b := by simp at ha hb; rw [ha, hb]
    subst this; rfl⟩
  obtain ⟨C, hCF, hmax⟩ := Finset.exists_max_image F Finset.card hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hCF
  refine ⟨C, mem_components.2 ⟨hCF.1, hCF.2.2, fun i hi j hj hij => ?_⟩, hCF.2.1⟩
  by_contra hjC
  have hmem : insert j C ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hj hCF.1, Finset.mem_insert_of_mem hCF.2.1,
      connectedSet_insert hCF.2.2 hi hij⟩
  have := hmax _ hmem
  rw [Finset.card_insert_of_notMem hjC] at this
  omega

theorem component_unique [DecidableEq V] {G : SimpleGraph V} {U C C' : Finset V}
    (hC : C ∈ components G U) (hC' : C' ∈ components G U) {x : V} (hx : x ∈ C)
    (hx' : x ∈ C') : C = C' := by
  rw [mem_components] at hC hC'
  have key : ∀ {C C' : Finset V}, (C ⊆ U ∧ ConnectedSet G C ∧
      ∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C) →
      (C' ⊆ U ∧ ConnectedSet G C' ∧ ∀ i ∈ C', ∀ j ∈ U, G.Adj i j → j ∈ C') →
      x ∈ C → x ∈ C' → C' ⊆ C := by
    intro C C' hC hC' hx hx' y hy
    exact conn_closed hC'.2.1 (fun z => z ∈ C)
      (fun a _ b hb hab ha => hC.2.2 a ha b (hC'.1 hb) hab) hx' hx y hy
  exact le_antisymm (key hC' hC hx' hx) (key hC hC' hx hx')


section Rec
variable {m : ℕ}

def restSet (G : SimpleGraph (Fin m)) (S γ : Finset (Fin m)) : Finset (Fin m) :=
  S.filter (fun j => j ∉ γ ∧ ∀ i ∈ γ, ¬ G.Adj i j)

def conns (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (v : Fin m) : Finset (Finset (Fin m)) :=
  S.powerset.filter (fun γ => v ∈ γ ∧ ConnectedSet G γ)

def wterm (G A : SimpleGraph (Fin m)) (Δ : ℕ) (s : ℝ) (U : Finset (Fin m)) : ℝ :=
  (-1 : ℝ) ^ (components G U).card * s ^ U.card * redWeight A Δ U

theorem wp_eq (G A : SimpleGraph (Fin m)) (Δ : ℕ) (S : Finset (Fin m)) (s : ℝ) :
    weightedPolynomial G A Δ S s = ∑ U ∈ S.powerset, wterm G A Δ s U := rfl

theorem wp_empty (G A : SimpleGraph (Fin m)) (Δ : ℕ) (s : ℝ) :
    weightedPolynomial G A Δ ∅ s = 1 := by
  have hc : ∀ H : SimpleGraph (Fin m), components H ∅ = ∅ := by
    intro H
    ext C
    rw [mem_components]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hC hc
    obtain ⟨x, hx⟩ := hc.1
    exact absurd (hC hx) (Finset.notMem_empty x)
  simp [weightedPolynomial, redWeight, hc]

theorem wterm_union {G A : SimpleGraph (Fin m)} (hred : A ≤ G) (Δ : ℕ) (s : ℝ)
    {γ W : Finset (Fin m)} (hγ : ConnectedSet G γ) (hdisj : Disjoint γ W)
    (hna : ∀ i ∈ γ, ∀ j ∈ W, ¬ G.Adj i j) :
    wterm G A Δ s (γ ∪ W) = -(s ^ γ.card * redWeight A Δ γ) * wterm G A Δ s W := by
  unfold wterm
  have hcomp : (components G (γ ∪ W)).card = (components G W).card + 1 := by
    rw [components_union hdisj hna, components_of_connected hγ,
      Finset.card_union_of_disjoint, Finset.card_singleton, add_comm]
    rw [← components_of_connected hγ]
    exact components_disjoint hdisj
  rw [hcomp, Finset.card_union_of_disjoint hdisj,
    redWeight_union Δ hdisj (fun i hi j hj h => hna i hi j hj (hred h))]
  ring

theorem recurrence {G A : SimpleGraph (Fin m)} (hred : A ≤ G) (Δ : ℕ) (s : ℝ)
    {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S) :
    weightedPolynomial G A Δ S s = weightedPolynomial G A Δ (S.erase v) s -
      ∑ γ ∈ conns G S v, s ^ γ.card * redWeight A Δ γ *
        weightedPolynomial G A Δ (restSet G S γ) s := by
  simp only [wp_eq]
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun U => v ∈ U)]
  have h1 : S.powerset.filter (fun U => v ∉ U) = (S.erase v).powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hU, hvU⟩ x hx
      exact Finset.mem_erase.2 ⟨fun h => hvU (h ▸ hx), hU hx⟩
    · intro hU
      exact ⟨hU.trans (Finset.erase_subset _ _), fun h => (Finset.mem_erase.1 (hU h)).1 rfl⟩
  rw [h1]
  have h2 : ∑ U ∈ S.powerset.filter (fun U => v ∈ U), wterm G A Δ s U =
      ∑ x ∈ (conns G S v).sigma (fun γ => (restSet G S γ).powerset),
        wterm G A Δ s (x.1 ∪ x.2) := by
    symm
    refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨γ, W⟩ hx
      simp only [Finset.mem_sigma, conns, restSet, Finset.mem_filter,
        Finset.mem_powerset] at hx
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset hx.1.1 (fun j hj => (Finset.mem_filter.1 (hx.2 hj)).1),
        Finset.mem_union_left _ hx.1.2.1⟩
    · rintro ⟨γ, W⟩ hx ⟨γ', W'⟩ hx' heq
      simp only [Finset.mem_sigma, conns, restSet, Finset.mem_filter,
        Finset.mem_powerset] at hx hx'
      simp only at heq
      have prep : ∀ {γ W : Finset (Fin m)}, ConnectedSet G γ →
          (W ⊆ S.filter (fun j => j ∉ γ ∧ ∀ i ∈ γ, ¬ G.Adj i j)) →
          Disjoint γ W ∧ (∀ i ∈ γ, ∀ j ∈ W, ¬ G.Adj i j) ∧ γ ∈ components G (γ ∪ W) := by
        intro γ W hγ hW
        have hd : Disjoint γ W := Finset.disjoint_right.2
          (fun j hj => (Finset.mem_filter.1 (hW hj)).2.1)
        have hn : ∀ i ∈ γ, ∀ j ∈ W, ¬ G.Adj i j :=
          fun i hi j hj => (Finset.mem_filter.1 (hW hj)).2.2 i hi
        refine ⟨hd, hn, ?_⟩
        rw [components_union hd hn, components_of_connected hγ]
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      obtain ⟨hd, -, hc⟩ := prep hx.1.2.2 hx.2
      obtain ⟨hd', -, hc'⟩ := prep hx'.1.2.2 hx'.2
      rw [heq] at hc
      have hγ : γ = γ' := component_unique hc hc' hx.1.2.1 hx'.1.2.1
      subst hγ
      have hW : W = W' := by
        have e1 : W = (γ ∪ W) \ γ := by
          rw [Finset.union_sdiff_left]; exact (Finset.sdiff_eq_self_of_disjoint hd.symm).symm
        have e2 : W' = (γ ∪ W') \ γ := by
          rw [Finset.union_sdiff_left]; exact (Finset.sdiff_eq_self_of_disjoint hd'.symm).symm
        rw [e1, e2, heq]
      subst hW
      rfl
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU
      obtain ⟨C, hC, hvC⟩ := exists_component G hU.2
      have hC' := mem_components.1 hC
      refine ⟨⟨C, U \ C⟩, ?_, Finset.union_sdiff_of_subset hC'.1⟩
      simp only [Finset.mem_sigma, conns, restSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨hC'.1.trans hU.1, hvC, hC'.2.1⟩, fun j hj => ?_⟩
      have hj' := Finset.mem_sdiff.1 hj
      exact Finset.mem_filter.2 ⟨hU.1 hj'.1, hj'.2,
        fun i hi hij => hj'.2 (hC'.2.2 i hi j hj'.1 hij)⟩
  rw [h2, Finset.sum_sigma' (conns G S v) (fun γ => (restSet G S γ).powerset)
    (fun γ W => wterm G A Δ s (γ ∪ W)) |>.symm]
  have h3 : ∀ γ ∈ conns G S v, ∑ W ∈ (restSet G S γ).powerset, wterm G A Δ s (γ ∪ W) =
      -(s ^ γ.card * redWeight A Δ γ * ∑ W ∈ (restSet G S γ).powerset, wterm G A Δ s W) := by
    intro γ hγ
    simp only [conns, Finset.mem_filter] at hγ
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun W hW => ?_)
    have hW := Finset.mem_powerset.1 hW
    rw [wterm_union hred Δ s hγ.2.2
      (Finset.disjoint_right.2 (fun j hj => (Finset.mem_filter.1 (hW hj)).2.1))
      (fun i hi j hj => (Finset.mem_filter.1 (hW hj)).2.2 i hi)]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib]
  ring

end Rec


section Restr
variable {m : ℕ}

theorem step_closer {W : Type} {H : SimpleGraph W} {x y : W} (hxy : x ≠ y) (p : H.Walk x y) :
    ∃ z, H.Adj x z ∧ H.dist z y + 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons h q =>
    refine ⟨_, h, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    exact Nat.add_le_add_right (SimpleGraph.dist_le q) 1

theorem parent_exists (G : SimpleGraph (Fin m)) {γ : Finset (Fin m)} (hγ : ConnectedSet G γ)
    {v : Fin m} (hv : v ∈ γ) :
    ∃ f : Fin m → ℕ, ∃ p : Fin m → Fin m,
      ∀ a ∈ γ, a ≠ v → p a ∈ γ ∧ G.Adj a (p a) ∧ f (p a) < f a := by
  let f : Fin m → ℕ := fun a => if h : a ∈ γ then
    (G.induce (γ : Set (Fin m))).dist ⟨a, h⟩ ⟨v, hv⟩ else 0
  have hex : ∀ a, ∃ z, a ∈ γ → a ≠ v → z ∈ γ ∧ G.Adj a z ∧ f z < f a := by
    intro a
    by_cases ha : a ∈ γ
    · by_cases hav : a = v
      · exact ⟨a, fun _ h => absurd hav h⟩
      · obtain ⟨w, hw⟩ := (hγ.2 ⟨a, ha⟩ ⟨v, hv⟩).exists_walk_length_eq_dist
        have hne : (⟨a, ha⟩ : (γ : Set (Fin m))) ≠ ⟨v, hv⟩ := fun h => hav (congrArg Subtype.val h)
        obtain ⟨z, hz, hd⟩ := step_closer hne w
        refine ⟨z.1, fun _ _ => ⟨z.2, hz, ?_⟩⟩
        have hz2 : (z.1 ∈ γ) := z.2
        simp only [f, dif_pos ha, dif_pos hz2]
        have e : (⟨(z : Fin m), hz2⟩ : ↥(γ : Set (Fin m))) = z := Subtype.ext rfl
        rw [e]
        omega
    · exact ⟨a, fun h => absurd h ha⟩
  choose p hp using hex
  exact ⟨f, p, fun a ha hav => hp a ha hav⟩

def restr (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : SimpleGraph (Fin m) where
  Adj i j := G.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨by intro i j h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro i h; exact G.loopless.irrefl i h.1⟩

def degIn (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (v : Fin m) : ℕ :=
  (S.filter (G.Adj v)).card

theorem degree_eq (G : SimpleGraph (Fin m)) (v : Fin m) :
    degree G v = (Finset.univ.filter (G.Adj v)).card := by
  unfold degree
  congr 1

theorem restr_le {G A : SimpleGraph (Fin m)} (hred : A ≤ G) (S : Finset (Fin m)) :
    restr A S ≤ restr G S := fun i j h => ⟨hred h.1, h.2⟩

theorem degree_restr (G : SimpleGraph (Fin m)) {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S) :
    degree (restr G S) v = degIn G S v := by
  rw [degree_eq, degIn]
  congr 1
  ext j
  simp [restr, hv, and_comm]

theorem degIn_le (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (v : Fin m) :
    degIn G S v ≤ degree G v := by
  rw [degree_eq, degIn]
  exact Finset.card_le_card (fun j hj => by simp at hj ⊢; exact hj.2)

theorem degBound_restr {G : SimpleGraph (Fin m)} {Δ : ℕ} (h : DegreeBound G Δ)
    (S : Finset (Fin m)) : DegreeBound (restr G S) Δ := by
  intro v
  refine le_trans ?_ (h v)
  rw [degree_eq, degree_eq]
  exact Finset.card_le_card (fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩)

theorem restr_agree (G : SimpleGraph (Fin m)) {S U : Finset (Fin m)} (hU : U ⊆ S) :
    ∀ i ∈ U, ∀ j ∈ U, ((restr G S).Adj i j ↔ G.Adj i j) := by
  intro i hi j hj
  simp [restr, hU hi, hU hj]

theorem connectedSum_eq_conns (G A : SimpleGraph (Fin m)) (Δ : ℕ) (S : Finset (Fin m))
    (v : Fin m) (u : ℝ) :
    connectedSum G A Δ S v u = ∑ γ ∈ conns G S v, u ^ γ.card * redWeight A Δ γ := by
  unfold connectedSum conns
  congr 1

theorem connectedSum_restr (G A : SimpleGraph (Fin m)) (Δ : ℕ) {S : Finset (Fin m)} {v : Fin m}
    (hv : v ∈ S) (u : ℝ) :
    connectedSum (restr G S) (restr A S) Δ Finset.univ v u = connectedSum G A Δ S v u := by
  rw [connectedSum_eq_conns, connectedSum_eq_conns]
  have hset : conns (restr G S) Finset.univ v = conns G S v := by
    ext U
    simp only [conns, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, hvU, hU⟩
      have hUS : U ⊆ S := fun y hy =>
        conn_closed hU (fun z => z ∈ S) (fun a _ b _ hab _ => hab.2.2) hvU hv y hy
      exact ⟨hUS, hvU, (connectedSet_congr (restr_agree G hUS)).1 hU⟩
    · rintro ⟨hUS, hvU, hU⟩
      exact ⟨Finset.subset_univ _, hvU, (connectedSet_congr (restr_agree G hUS)).2 hU⟩
  rw [hset]
  refine Finset.sum_congr rfl (fun U hU => ?_)
  have hUS : U ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1
  unfold redWeight
  rw [components_congr (restr_agree A hUS)]

end Restr


section Peel
variable {m : ℕ}

theorem degIn_le_of_lost (G : SimpleGraph (Fin m)) {Δ : ℕ} (hdeg : DegreeBound G Δ)
    {T : Finset (Fin m)} {d y : Fin m} (hy : G.Adj d y) (hyT : y ∉ T) :
    degIn G T d ≤ Δ - 1 := by
  have h1 : T.filter (G.Adj d) ⊆ (Finset.univ.filter (G.Adj d)).erase y := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.2 ⟨fun h => hyT (h ▸ hz.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.2⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)] at h2
  have h3 := hdeg d
  rw [degree_eq] at h3
  unfold degIn
  omega

theorem peel (G A : SimpleGraph (Fin m)) (Δ : ℕ) (hdeg : DegreeBound G Δ) (s x : ℝ)
    (hx : 0 ≤ 1 - x) (T0 : Finset (Fin m))
    (hIH : ∀ T' ⊆ T0, ∀ w ∈ T', degIn G T' w ≤ Δ - 1 →
      (1 - x) * weightedPolynomial G A Δ (T'.erase w) s ≤ weightedPolynomial G A Δ T' s)
    (f : Fin m → ℕ) :
    ∀ (n : ℕ) (D T : Finset (Fin m)), D.card = n → T ⊆ T0 → D ⊆ T →
      (∀ d ∈ D, ∃ y, G.Adj d y ∧ (y ∉ T ∨ (y ∈ D ∧ f y < f d))) →
      (1 - x) ^ D.card * weightedPolynomial G A Δ (T \ D) s ≤ weightedPolynomial G A Δ T s := by
  intro n
  induction n with
  | zero =>
    intro D T hD _ _ _
    rw [Finset.card_eq_zero.1 hD]
    simp
  | succ n ih =>
    intro D T hD hT0 hDT hcond
    have hne : D.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image D f hne
    obtain ⟨y, hy, hyc⟩ := hcond d hd
    have hyT : y ∉ T := by
      rcases hyc with h | ⟨hyD, hlt⟩
      · exact h
      · exact absurd (hmin y hyD) (by omega)
    have hstep := hIH T hT0 d (hDT hd) (degIn_le_of_lost G hdeg hy hyT)
    have hrec := ih (D.erase d) (T.erase d) (by rw [Finset.card_erase_of_mem hd]; omega)
      ((Finset.erase_subset _ _).trans hT0) (Finset.erase_subset_erase _ hDT) (by
        intro d' hd'
        obtain ⟨y', hy', hc'⟩ := hcond d' (Finset.mem_of_mem_erase hd')
        refine ⟨y', hy', ?_⟩
        rcases hc' with h | ⟨hyD, hlt⟩
        · left; exact fun h' => h (Finset.mem_of_mem_erase h')
        · by_cases hyd : y' = d
          · left; rw [hyd]; exact Finset.notMem_erase d T
          · right; exact ⟨Finset.mem_erase.2 ⟨hyd, hyD⟩, hlt⟩)
    have hset : T.erase d \ D.erase d = T \ D := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨fun h => h3 (h ▸ hd), h2⟩, fun h => h3 h.2⟩
    rw [hset, Finset.card_erase_of_mem hd] at hrec
    have hc : D.card = (D.card - 1) + 1 := by omega
    rw [hc, pow_succ]
    calc (1 - x) ^ (D.card - 1) * (1 - x) * weightedPolynomial G A Δ (T \ D) s
        = (1 - x) * ((1 - x) ^ (D.card - 1) * weightedPolynomial G A Δ (T \ D) s) := by ring
      _ ≤ (1 - x) * weightedPolynomial G A Δ (T.erase d) s :=
          mul_le_mul_of_nonneg_left hrec hx
      _ ≤ _ := hstep

end Peel


section Step
variable {m : ℕ}

theorem gamma_bound (G A : SimpleGraph (Fin m)) (Δ : ℕ) (hdeg : DegreeBound G Δ) (s x : ℝ)
    (hx0 : 0 ≤ 1 - x) (hx1 : 1 - x ≤ 1) {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S)
    (hIHpos : ∀ T' ⊆ S.erase v, 0 ≤ weightedPolynomial G A Δ T' s)
    (hIH : ∀ T' ⊆ S.erase v, ∀ w ∈ T', degIn G T' w ≤ Δ - 1 →
      (1 - x) * weightedPolynomial G A Δ (T'.erase w) s ≤ weightedPolynomial G A Δ T' s)
    {γ : Finset (Fin m)} (hγ : γ ∈ conns G S v) :
    (1 - x) ^ (degIn G S v + (Δ - 1) * (γ.card - 1)) *
      weightedPolynomial G A Δ (restSet G S γ) s ≤ weightedPolynomial G A Δ (S.erase v) s := by
  simp only [conns, Finset.mem_filter, Finset.mem_powerset] at hγ
  obtain ⟨hγS, hvγ, hγc⟩ := hγ
  obtain ⟨f, p, hp⟩ := parent_exists G hγc hvγ
  set T := S.erase v with hT
  let D := T.filter (fun j => j ∈ γ ∨ ∃ i ∈ γ, G.Adj i j)
  let f' : Fin m → ℕ := fun j => if j ∈ γ then f j else γ.sup f + 1
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hmemD : ∀ j, j ≠ v → j ∈ γ → j ∈ D := fun j hj hjγ =>
    Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hj, hγS hjγ⟩, Or.inl hjγ⟩
  have hcond : ∀ d ∈ D, ∃ y, G.Adj d y ∧ (y ∉ T ∨ (y ∈ D ∧ f' y < f' d)) := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    have hdv : d ≠ v := (Finset.mem_erase.1 hd'.1).1
    by_cases hdγ : d ∈ γ
    · obtain ⟨hpγ, hadj, hlt⟩ := hp d hdγ hdv
      refine ⟨p d, hadj, ?_⟩
      by_cases hpv : p d = v
      · left; rw [hpv]; exact Finset.notMem_erase v S
      · right
        refine ⟨hmemD _ hpv hpγ, ?_⟩
        simp only [f', if_pos hpγ, if_pos hdγ]
        exact hlt
    · obtain ⟨i, hi, hadj⟩ := hd'.2.resolve_left hdγ
      refine ⟨i, hadj.symm, ?_⟩
      by_cases hiv : i = v
      · left; rw [hiv]; exact Finset.notMem_erase v S
      · right
        refine ⟨hmemD _ hiv hi, ?_⟩
        simp only [f', if_pos hi, if_neg hdγ]
        exact Nat.lt_succ_of_le (Finset.le_sup hi)
  have hpeel := peel G A Δ hdeg s x hx0 T (fun T' hT' w hw hdw => hIH T' hT' w hw hdw) f'
    D.card D T rfl le_rfl hDT hcond
  have hset : T \ D = restSet G S γ := by
    ext z
    simp only [D, T, restSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hzv, hzS⟩, hn⟩
      push Not at hn
      exact ⟨hzS, fun h => hn ⟨hzv, hzS⟩ |>.1 h, fun i hi hadj => (hn ⟨hzv, hzS⟩).2 i hi hadj⟩
    · rintro ⟨hzS, hzγ, hzn⟩
      refine ⟨⟨fun h => hzγ (h ▸ hvγ), hzS⟩, ?_⟩
      rintro ⟨-, h | ⟨i, hi, hadj⟩⟩
      · exact hzγ h
      · exact hzn i hi hadj
  rw [hset] at hpeel
  -- counting
  have hsub : D ⊆ (S.filter (G.Adj v)) ∪
      (γ.erase v).biUnion (fun a => (Finset.univ.filter (G.Adj a)).erase (p a)) := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have hwv : w ≠ v := (Finset.mem_erase.1 hw'.1).1
    have hwS : w ∈ S := (Finset.mem_erase.1 hw'.1).2
    by_cases hwγ : w ∈ γ
    · obtain ⟨hpγ, hadj, hlt⟩ := hp w hwγ hwv
      by_cases hpv : p w = v
      · apply Finset.mem_union_left
        exact Finset.mem_filter.2 ⟨hwS, hpv ▸ hadj.symm⟩
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.2 ⟨p w, Finset.mem_erase.2 ⟨hpv, hpγ⟩, ?_⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm⟩⟩
        intro heq
        have h1 := (hp (p w) hpγ hpv).2.2
        have h2 := congrArg f heq
        omega
    · obtain ⟨i, hi, hadj⟩ := hw'.2.resolve_left hwγ
      by_cases hiv : i = v
      · apply Finset.mem_union_left
        exact Finset.mem_filter.2 ⟨hwS, hiv ▸ hadj⟩
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hiv, hi⟩, ?_⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩⟩
        intro heq
        exact hwγ (heq ▸ (hp i hi hiv).1)
  have hcard : D.card ≤ degIn G S v + (Δ - 1) * (γ.card - 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
    have : ∀ a ∈ γ.erase v, ((Finset.univ.filter (G.Adj a)).erase (p a)).card ≤ Δ - 1 := by
      intro a ha
      have ha' := Finset.mem_erase.1 ha
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hp a ha'.2 ha'.1).2.1⟩)]
      have := hdeg a
      rw [degree_eq] at this
      omega
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hvγ, smul_eq_mul, mul_comm]
  have hQr : 0 ≤ weightedPolynomial G A Δ (restSet G S γ) s := by
    rw [← hset]; exact hIHpos _ Finset.sdiff_subset
  calc (1 - x) ^ (degIn G S v + (Δ - 1) * (γ.card - 1)) *
        weightedPolynomial G A Δ (restSet G S γ) s
      ≤ (1 - x) ^ D.card * weightedPolynomial G A Δ (restSet G S γ) s :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 hcard) hQr
    _ ≤ _ := hpeel

theorem step {G A : SimpleGraph (Fin m)} (hred : A ≤ G) (Δ : ℕ) (hdeg : DegreeBound G Δ)
    (s x u : ℝ) (hs0 : 0 ≤ s) (hxpos : 0 < 1 - x) (hx1 : 1 - x ≤ 1)
    (hsu : s ≤ u * (1 - x) ^ (Δ - 1)) (hw : ∀ γ, 0 ≤ redWeight A Δ γ)
    {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S)
    (hIHpos : ∀ T' ⊆ S.erase v, 0 ≤ weightedPolynomial G A Δ T' s)
    (hIH : ∀ T' ⊆ S.erase v, ∀ w ∈ T', degIn G T' w ≤ Δ - 1 →
      (1 - x) * weightedPolynomial G A Δ (T'.erase w) s ≤ weightedPolynomial G A Δ T' s) :
    weightedPolynomial G A Δ (S.erase v) s *
        ((1 - x) ^ (degIn G S v - (Δ - 1)) - connectedSum G A Δ S v u) ≤
      (1 - x) ^ (degIn G S v - (Δ - 1)) * weightedPolynomial G A Δ S s := by
  rw [recurrence hred Δ s hv, connectedSum_eq_conns]
  set ε := (1 - x) ^ (degIn G S v - (Δ - 1)) with hε
  set QT := weightedPolynomial G A Δ (S.erase v) s with hQT
  have hε0 : 0 ≤ ε := pow_nonneg hxpos.le _
  have hQT0 : 0 ≤ QT := hIHpos _ le_rfl
  have hb0 : 0 < (1 - x) ^ (Δ - 1) := pow_pos hxpos _
  have hu : 0 ≤ u := by
    by_contra h
    push Not at h
    have : u * (1 - x) ^ (Δ - 1) < 0 := mul_neg_of_neg_of_pos h hb0
    linarith
  have key : ε * ∑ γ ∈ conns G S v, s ^ γ.card * redWeight A Δ γ *
        weightedPolynomial G A Δ (restSet G S γ) s ≤
      QT * ∑ γ ∈ conns G S v, u ^ γ.card * redWeight A Δ γ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ hγ => ?_)
    have gb := gamma_bound G A Δ hdeg s x hxpos.le hx1 hv hIHpos hIH hγ
    have hk : 1 ≤ γ.card := Finset.card_pos.2 ⟨v, (Finset.mem_filter.1 hγ).2.1⟩
    have hQr : 0 ≤ weightedPolynomial G A Δ (restSet G S γ) s := hIHpos _ (by
      intro z hz
      have hz' := Finset.mem_filter.1 hz
      exact Finset.mem_erase.2 ⟨fun h => hz'.2.1 (h ▸ (Finset.mem_filter.1 hγ).2.1), hz'.1⟩)
    have hsk : s ^ γ.card ≤ (u * (1 - x) ^ (Δ - 1)) ^ γ.card := pow_le_pow_left₀ hs0 hsu _
    have hexp : degIn G S v + (Δ - 1) * (γ.card - 1) ≤
        (degIn G S v - (Δ - 1)) + (Δ - 1) * γ.card := by
      have : (Δ - 1) * γ.card = (Δ - 1) * (γ.card - 1) + (Δ - 1) := by
        conv_lhs => rw [show γ.card = (γ.card - 1) + 1 by omega]
        ring
      omega
    have hwγ := hw γ
    calc ε * (s ^ γ.card * redWeight A Δ γ * weightedPolynomial G A Δ (restSet G S γ) s)
        ≤ ε * ((u * (1 - x) ^ (Δ - 1)) ^ γ.card * redWeight A Δ γ *
            weightedPolynomial G A Δ (restSet G S γ) s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsk hwγ) hQr) hε0
      _ = u ^ γ.card * redWeight A Δ γ * ((1 - x) ^ ((degIn G S v - (Δ - 1)) +
            (Δ - 1) * γ.card) * weightedPolynomial G A Δ (restSet G S γ) s) := by
          rw [hε, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ u ^ γ.card * redWeight A Δ γ * ((1 - x) ^ (degIn G S v + (Δ - 1) * (γ.card - 1)) *
            weightedPolynomial G A Δ (restSet G S γ) s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hxpos.le hx1 hexp) hQr) (mul_nonneg (pow_nonneg hu _) hwγ)
      _ ≤ u ^ γ.card * redWeight A Δ γ * QT :=
          mul_le_mul_of_nonneg_left gb (mul_nonneg (pow_nonneg hu _) hwγ)
      _ = QT * (u ^ γ.card * redWeight A Δ γ) := by ring
  rw [mul_sub, mul_sub]
  linarith [key, mul_comm QT ε]

end Step


section Main
variable {m : ℕ}

theorem pos_main (G A : SimpleGraph (Fin m)) (hred : A ≤ G) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (hdegree : DegreeBound G Δ) (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ criticalT Δ) :
    ∀ n : ℕ, ∀ S : Finset (Fin m), S.card ≤ n →
      0 < weightedPolynomial G A Δ S s ∧
      ∀ w ∈ S, degIn G S w ≤ Δ - 1 →
        (1 - criticalX Δ) * weightedPolynomial G A Δ (S.erase w) s ≤
          weightedPolynomial G A Δ S s := by
  obtain ⟨hx0, -, h2bx, ht0, -, -, -, -⟩ := threshold_params Δ hΔ
  set x := criticalX Δ with hxdef
  have hb1 : (1 : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ Δ - 1 := by omega
    exact_mod_cast this
  have hxx : x ^ 2 + 2 * x ≤ 1 := by nlinarith
  have hxpos : 0 < 1 - x := by nlinarith
  have hx1 : 1 - x ≤ 1 := by linarith
  have hxsq : x * (1 + x) ≤ 1 - x := by nlinarith
  set u := treeActivity Δ with hudef
  have hsu : s ≤ u * (1 - x) ^ (Δ - 1) := by
    rw [hudef, treeActivity, div_mul_cancel₀ _ (pow_ne_zero _ hxpos.ne')]
    exact hst
  have hw : ∀ γ : Finset (Fin m), 0 ≤ redWeight A Δ γ := by
    intro γ
    unfold redWeight
    refine Finset.prod_nonneg (fun C _ => ?_)
    split_ifs
    · unfold eta alpha
      positivity
    · exact zero_le_one
  have hCS : ∀ S : Finset (Fin m), ∀ w ∈ S,
      (degIn G S w ≤ Δ - 1 → connectedSum G A Δ S w u ≤ x) ∧
      (degIn G S w = (Δ - 1) + 1 → connectedSum G A Δ S w u < x * (1 + x)) := by
    intro S w hwS
    have h := (colored_tree_sum_bound (restr G S) (restr A S) (restr_le hred S) Δ hΔ
      (degBound_restr hdegree S)).2 w
    rw [degree_restr G hwS, connectedSum_restr G A Δ hwS] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS), wp_empty]
    exact ⟨one_pos, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  | succ n ih =>
    intro S hS
    have hsub : ∀ w ∈ S, ∀ T' ⊆ S.erase w, T'.card ≤ n := by
      intro w hw T' hT'
      have := Finset.card_le_card hT'
      rw [Finset.card_erase_of_mem hw] at this
      omega
    have IHpos : ∀ w ∈ S, ∀ T' ⊆ S.erase w, 0 ≤ weightedPolynomial G A Δ T' s :=
      fun w hw T' hT' => (ih T' (hsub w hw T' hT')).1.le
    have IHr : ∀ w ∈ S, ∀ T' ⊆ S.erase w, ∀ w' ∈ T', degIn G T' w' ≤ Δ - 1 →
        (1 - x) * weightedPolynomial G A Δ (T'.erase w') s ≤ weightedPolynomial G A Δ T' s :=
      fun w hw T' hT' => (ih T' (hsub w hw T' hT')).2
    have ratio : ∀ w ∈ S, degIn G S w ≤ Δ - 1 →
        (1 - x) * weightedPolynomial G A Δ (S.erase w) s ≤ weightedPolynomial G A Δ S s := by
      intro w hwS hd
      have st := step hred Δ hdegree s x u hs0 hxpos hx1 hsu hw hwS (IHpos w hwS) (IHr w hwS)
      rw [show degIn G S w - (Δ - 1) = 0 by omega, pow_zero, one_mul] at st
      have hc := (hCS S w hwS).1 hd
      have hQT := IHpos w hwS _ le_rfl
      calc (1 - x) * weightedPolynomial G A Δ (S.erase w) s
          ≤ weightedPolynomial G A Δ (S.erase w) s * (1 - connectedSum G A Δ S w u) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hQT
        _ ≤ _ := st
    refine ⟨?_, ratio⟩
    rcases S.eq_empty_or_nonempty with hS0 | ⟨w, hwS⟩
    · rw [hS0, wp_empty]; exact one_pos
    have hQT : 0 < weightedPolynomial G A Δ (S.erase w) s :=
      (ih _ (hsub w hwS _ le_rfl)).1
    by_cases hd : degIn G S w ≤ Δ - 1
    · have := ratio w hwS hd
      have := mul_pos hxpos hQT
      linarith
    · have hd' : degIn G S w = (Δ - 1) + 1 := by
        have := (degIn_le G S w).trans (hdegree w)
        omega
      have st := step hred Δ hdegree s x u hs0 hxpos hx1 hsu hw hwS (IHpos w hwS) (IHr w hwS)
      rw [show degIn G S w - (Δ - 1) = 1 by omega, pow_one] at st
      have hc := (hCS S w hwS).2 hd'
      have hpos : 0 < weightedPolynomial G A Δ (S.erase w) s * (1 - x - connectedSum G A Δ S w u) :=
        mul_pos hQT (by linarith)
      have h3 : 0 < (1 - x) * weightedPolynomial G A Δ S s := lt_of_lt_of_le hpos st
      exact pos_of_mul_pos_right h3 hxpos.le

end Main

end SPE_PQ

open SharpPauliEntanglement.Exact SPE_PQ in
theorem solution {m : ℕ} (G A : SimpleGraph (Fin m)) (hred : A ≤ G)
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdegree : DegreeBound G Δ) :
    ∀ S : Finset (Fin m), ∀ s : ℝ, 0 ≤ s → s ≤ criticalT Δ →
      0 < weightedPolynomial G A Δ S s := by
  intro S s hs hst
  exact (pos_main G A hred Δ hΔ hdegree s hs hst S.card S le_rfl).1
