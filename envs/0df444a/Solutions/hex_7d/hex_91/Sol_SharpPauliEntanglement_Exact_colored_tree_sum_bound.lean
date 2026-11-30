-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.colored_tree_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:53.020127+00:00
-- url     : https://prove2.me/submissions/d495b79a-5e5f-44ee-9d66-cd411e16e376

import Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPE_CT
open SharpPauliEntanglement.Exact
variable {V : Type} [Fintype V] [DecidableEq V]
def Reach (G : SimpleGraph V) (U : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y)
theorem reach_refl (G : SimpleGraph V) (U : Finset V) (a : V) : Reach G U a a :=
  Relation.ReflTransGen.refl
theorem reach_trans {G : SimpleGraph V} {U : Finset V} {a b c : V}
    (h1 : Reach G U a b) (h2 : Reach G U b c) : Reach G U a c :=
  Relation.ReflTransGen.trans h1 h2
theorem reach_adj {G : SimpleGraph V} {U : Finset V} {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (h : G.Adj a b) : Reach G U a b :=
  Relation.ReflTransGen.single ⟨ha, hb, h⟩
theorem reach_symm {G : SimpleGraph V} {U : Finset V} {a b : V} (h : Reach G U a b) :
    Reach G U b a := by
  induction h with
  | refl => exact reach_refl _ _ _
  | tail _ hst ih =>
    exact reach_trans (reach_adj hst.2.1 hst.1 hst.2.2.symm) ih
theorem reach_mem {G : SimpleGraph V} {U : Finset V} {a b : V} (h : Reach G U a b)
    (ha : a ∈ U) : b ∈ U := by
  induction h with
  | refl => exact ha
  | tail _ hst _ => exact hst.2.1
theorem reach_mono {G : SimpleGraph V} {U U' : Finset V} (hU : U ⊆ U') {a b : V}
    (h : Reach G U a b) : Reach G U' a b :=
  Relation.ReflTransGen.mono (fun _ _ hxy => ⟨hU hxy.1, hU hxy.2.1, hxy.2.2⟩) _ _ h
theorem reach_graph_mono {G G' : SimpleGraph V} (hG : G ≤ G') {U : Finset V} {a b : V}
    (h : Reach G U a b) : Reach G' U a b :=
  Relation.ReflTransGen.mono (fun _ _ hxy => ⟨hxy.1, hxy.2.1, hG hxy.2.2⟩) _ _ h
theorem reach_within {G : SimpleGraph V} {U : Finset V} {a b : V} (h : Reach G U a b) :
    Reach G (U.filter (fun c => Reach G U a c)) a b := by
  induction h with
  | refl => exact reach_refl _ _ _
  | @tail c d hac hcd ih =>
    refine reach_trans ih (reach_adj ?_ ?_ hcd.2.2)
    · exact Finset.mem_filter.2 ⟨hcd.1, hac⟩
    · exact Finset.mem_filter.2 ⟨hcd.2.1, Relation.ReflTransGen.tail hac hcd⟩
theorem reach_exit {G : SimpleGraph V} {U C : Finset V} {a b : V} (h : Reach G U a b)
    (ha : a ∈ C) (hb : b ∉ C) : ∃ c ∈ C, ∃ d ∈ U, d ∉ C ∧ G.Adj c d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ C
    · exact ⟨c, hc, d, hcd.2.1, hb, hcd.2.2⟩
    · exact ih hc
theorem reach_induce {G : SimpleGraph V} {U : Finset V} (x y : (U : Set V))
    (h : (G.induce (U : Set V)).Reachable x y) : Reach G U x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact Relation.ReflTransGen.lift (p := fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y) Subtype.val
    (fun p q hpq => ⟨p.2, q.2, by simpa using hpq⟩) _ _ h
theorem induce_of_reach {G : SimpleGraph V} {U : Finset V} {a b : V} (ha : a ∈ U)
    (h : Reach G U a b) :
    ∃ hb : b ∈ U, (G.induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @tail c d _ hcd ih =>
    obtain ⟨hc, hr⟩ := ih
    refine ⟨hcd.2.1, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    simpa using hcd.2.2
theorem connectedSet_iff (G : SimpleGraph V) (U : Finset V) :
    ConnectedSet G U ↔ U.Nonempty ∧ ∀ a ∈ U, ∀ b ∈ U, Reach G U a b := by
  constructor
  · rintro ⟨hne, hpc⟩
    refine ⟨hne, fun a ha b hb => ?_⟩
    exact reach_induce ⟨a, ha⟩ ⟨b, hb⟩ (hpc _ _)
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun x y => ?_⟩
    obtain ⟨_, hr⟩ := induce_of_reach x.2 (h x x.2 y y.2)
    exact hr
theorem connectedSet_of_root (G : SimpleGraph V) (U : Finset V) (r : V) (hr : r ∈ U)
    (h : ∀ a ∈ U, Reach G U r a) : ConnectedSet G U := by
  rw [connectedSet_iff]
  exact ⟨⟨r, hr⟩, fun a ha b hb => reach_trans (reach_symm (h a ha)) (h b hb)⟩
theorem connectedSet_mono_graph {G G' : SimpleGraph V} (hG : G ≤ G') {U : Finset V}
    (h : ConnectedSet G U) : ConnectedSet G' U := by
  rw [connectedSet_iff] at h ⊢
  exact ⟨h.1, fun a ha b hb => reach_graph_mono hG (h.2 a ha b hb)⟩
theorem mem_components_iff (G : SimpleGraph V) (U C : Finset V) :
    C ∈ components G U ↔ ∃ a ∈ U, C = U.filter (fun b => Reach G U a b) := by
  unfold components
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hCU, hconn, hclosed⟩
    have hconn' := (connectedSet_iff G C).1 hconn
    obtain ⟨a, ha⟩ := hconn'.1
    refine ⟨a, hCU ha, ?_⟩
    ext b
    rw [Finset.mem_filter]
    constructor
    · intro hb
      exact ⟨hCU hb, reach_mono hCU (hconn'.2 a ha b hb)⟩
    · rintro ⟨-, hab⟩
      clear hconn'
      induction hab with
      | refl => exact ha
      | @tail c d _ hcd ih => exact hclosed c ih d hcd.2.1 hcd.2.2
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · refine connectedSet_of_root G _ a (Finset.mem_filter.2 ⟨ha, reach_refl _ _ _⟩) ?_
      intro b hb
      exact reach_within (Finset.mem_filter.1 hb).2
    · intro i hi j hj hij
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hj, reach_trans hi.2 (reach_adj hi.1 hj hij)⟩
theorem components_of_connected {G : SimpleGraph V} {U : Finset V} (h : ConnectedSet G U) :
    components G U = {U} := by
  have h' := (connectedSet_iff G U).1 h
  ext C
  rw [mem_components_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    ext b
    rw [Finset.mem_filter]
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, h'.2 a ha b hb⟩⟩
  · rintro rfl
    obtain ⟨a, ha⟩ := h'.1
    refine ⟨a, ha, ?_⟩
    ext b
    rw [Finset.mem_filter]
    exact ⟨fun hb => ⟨hb, h'.2 a ha b hb⟩, fun hb => hb.1⟩
theorem components_empty (G : SimpleGraph V) : components G (∅ : Finset V) = ∅ := by
  ext C
  rw [mem_components_iff]
  simp
theorem components_union {G : SimpleGraph V} {U₁ U₂ : Finset V} (hd : Disjoint U₁ U₂)
    (hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ G.Adj a b) :
    components G (U₁ ∪ U₂) = components G U₁ ∪ components G U₂ := by
  have key : ∀ (W₁ W₂ : Finset V), (∀ a ∈ W₁, ∀ b ∈ W₂, ¬ G.Adj a b) →
      ∀ a ∈ W₁, ∀ b, Reach G (W₁ ∪ W₂) a b → b ∈ W₁ ∧ Reach G W₁ a b := by
    intro W₁ W₂ hs a ha b hab
    induction hab with
    | refl => exact ⟨ha, reach_refl _ _ _⟩
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hr⟩ := ih
      have hd1 : d ∈ W₁ := by
        rcases Finset.mem_union.1 hcd.2.1 with h | h
        · exact h
        · exact absurd hcd.2.2 (hs c hc d h)
      exact ⟨hd1, reach_trans hr (reach_adj hc hd1 hcd.2.2)⟩
  have hsep' : ∀ a ∈ U₂, ∀ b ∈ U₁, ¬ G.Adj a b := fun a ha b hb h => hsep b hb a ha h.symm
  have filt₁ : ∀ a ∈ U₁, (U₁ ∪ U₂).filter (fun b => Reach G (U₁ ∪ U₂) a b) =
      U₁.filter (fun b => Reach G U₁ a b) := by
    intro a ha
    ext b
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨_, hr⟩
      exact key U₁ U₂ hsep a ha b hr
    · rintro ⟨hb, hr⟩
      exact ⟨Or.inl hb, reach_mono Finset.subset_union_left hr⟩
  have filt₂ : ∀ a ∈ U₂, (U₁ ∪ U₂).filter (fun b => Reach G (U₁ ∪ U₂) a b) =
      U₂.filter (fun b => Reach G U₂ a b) := by
    intro a ha
    ext b
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨_, hr⟩
      rw [Finset.union_comm] at hr
      exact key U₂ U₁ hsep' a ha b hr
    · rintro ⟨hb, hr⟩
      exact ⟨Or.inr hb, reach_mono Finset.subset_union_right hr⟩
  ext C
  rw [Finset.mem_union, mem_components_iff, mem_components_iff, mem_components_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Finset.mem_union.1 ha with h | h
    · exact Or.inl ⟨a, h, filt₁ a h⟩
    · exact Or.inr ⟨a, h, filt₂ a h⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Finset.mem_union_left _ ha, (filt₁ a ha).symm⟩
    · exact ⟨a, Finset.mem_union_right _ ha, (filt₂ a ha).symm⟩
theorem components_subset {G : SimpleGraph V} {U C : Finset V} (h : C ∈ components G U) :
    C ⊆ U := by
  obtain ⟨a, _, rfl⟩ := (mem_components_iff G U C).1 h
  exact Finset.filter_subset _ _
theorem components_nonempty {G : SimpleGraph V} {U C : Finset V} (h : C ∈ components G U) :
    C.Nonempty := by
  obtain ⟨a, ha, rfl⟩ := (mem_components_iff G U C).1 h
  exact ⟨a, Finset.mem_filter.2 ⟨ha, reach_refl _ _ _⟩⟩
def compProd (A : SimpleGraph V) (U : Finset V) (φ : Finset V → ℝ) : ℝ :=
  ∏ C ∈ components A U, φ C
theorem compProd_union {A : SimpleGraph V} {U₁ U₂ : Finset V} (hd : Disjoint U₁ U₂)
    (hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ A.Adj a b) (φ : Finset V → ℝ) :
    compProd A (U₁ ∪ U₂) φ = compProd A U₁ φ * compProd A U₂ φ := by
  unfold compProd
  rw [components_union hd hsep]
  apply Finset.prod_union
  rw [Finset.disjoint_left]
  intro C h1 h2
  obtain ⟨a, ha⟩ := components_nonempty h1
  exact Finset.disjoint_left.1 hd (components_subset h1 ha) (components_subset h2 ha)
theorem compProd_empty (A : SimpleGraph V) (φ : Finset V → ℝ) :
    compProd A ∅ φ = 1 := by
  unfold compProd
  rw [components_empty]
  rfl
theorem compProd_connected {A : SimpleGraph V} {U : Finset V} (h : ConnectedSet A U)
    (φ : Finset V → ℝ) : compProd A U φ = φ U := by
  unfold compProd
  rw [components_of_connected h, Finset.prod_singleton]
theorem compProd_congr {A : SimpleGraph V} {U : Finset V} {φ ψ : Finset V → ℝ}
    (h : ∀ C, C ⊆ U → φ C = ψ C) : compProd A U φ = compProd A U ψ := by
  unfold compProd
  exact Finset.prod_congr rfl (fun C hC => h C (components_subset hC))
theorem compProd_nonneg (A : SimpleGraph V) (U : Finset V) {φ : Finset V → ℝ}
    (h : ∀ C, 0 ≤ φ C) : 0 ≤ compProd A U φ :=
  Finset.prod_nonneg (fun C _ => h C)
theorem compProd_fiber {A : SimpleGraph V} (U : Finset V) (o : V → V)
    (hsep : ∀ a ∈ U, ∀ b ∈ U, A.Adj a b → o a = o b) (φ : Finset V → ℝ) :
    compProd A U φ = ∏ j, compProd A (U.filter (fun a => o a = j)) φ := by
  have gen : ∀ (s : Finset V) (W : Finset V), W ⊆ U → (∀ a ∈ W, o a ∈ s) →
      compProd A W φ = ∏ j ∈ s, compProd A (W.filter (fun a => o a = j)) φ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W _ hW
      have : W = ∅ := by
        ext a
        simp only [Finset.notMem_empty, iff_false]
        intro ha
        exact Finset.notMem_empty _ (hW a ha)
      subst this
      rw [compProd_empty, Finset.prod_empty]
    | @insert j s hj ih =>
      intro W hWU hW
      have hsplit : W = W.filter (fun a => o a = j) ∪ W.filter (fun a => ¬ o a = j) :=
        (Finset.filter_union_filter_not_eq _ _).symm
      rw [Finset.prod_insert hj]
      conv_lhs => rw [hsplit]
      rw [compProd_union]
      · congr 1
        rw [ih (W.filter (fun a => ¬ o a = j)) ((Finset.filter_subset _ _).trans hWU)]
        · apply Finset.prod_congr rfl
          intro i hi
          congr 1
          ext a
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩
            exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            refine ⟨⟨h1, ?_⟩, h3⟩
            rintro h
            rw [h3] at h
            exact hj (h ▸ hi)
        · intro a ha
          rw [Finset.mem_filter] at ha
          rcases Finset.mem_insert.1 (hW a ha.1) with h | h
          · exact absurd h ha.2
          · exact h
      · exact Finset.disjoint_filter_filter_not _ _ _
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        exact hb.2 ((hsep a (hWU ha.1) b (hWU hb.1) hab) ▸ ha.2)
  exact gen Finset.univ U (subset_refl _) (fun a _ => Finset.mem_univ _)
end SPE_CT
namespace SPE_CT
section Scalar
variable (b : ℕ) (x : ℝ)
theorem sc_R_pow (hb : 1 ≤ b) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) :
    (3 + x) / 4 ≤ ((1 + x) / (1 + 3 * x / 2)) ^ b := by
  have hy : 0 < 1 + 3 * x / 2 := by linarith
  set a : ℝ := (1 + x) / (1 + 3 * x / 2) - 1 with ha
  have ha' : a = -(x / 2) / (1 + 3 * x / 2) := by
    rw [ha]; field_simp; ring
  have ha2 : -2 ≤ a := by
    rw [ha']
    have : x / 2 / (1 + 3 * x / 2) ≤ 1 := by
      rw [div_le_one hy]; linarith
    have h2 : -(x / 2) / (1 + 3 * x / 2) = -(x / 2 / (1 + 3 * x / 2)) := by ring
    rw [h2]; linarith
  have hB := one_add_mul_le_pow ha2 b
  have e : (1 + a) = (1 + x) / (1 + 3 * x / 2) := by rw [ha]; ring
  rw [e] at hB
  refine le_trans ?_ hB
  rw [ha']
  have hbx' : (b : ℝ) * x = (1 - x ^ 2) / 2 := by linarith
  have key : (b : ℝ) * (x / 2) / (1 + 3 * x / 2) ≤ (1 - x) / 4 := by
    rw [div_le_iff₀ hy]
    have : (b : ℝ) * (x / 2) = (1 - x ^ 2) / 4 := by rw [mul_div_assoc']; linarith
    rw [this]
    nlinarith
  have e2 : (b : ℝ) * (-(x / 2) / (1 + 3 * x / 2)) = -((b : ℝ) * (x / 2) / (1 + 3 * x / 2)) := by
    ring
  rw [e2]
  linarith
theorem sc_lam_pos (hx0 : 0 < x) : 0 < x / (1 + x) ^ b := by positivity
theorem sc_lam_lt (hb : 1 ≤ b) (hx0 : 0 < x) : x / (1 + x) ^ b < x := by
  have h1 : 1 < (1 + x) ^ b := one_lt_pow₀ (by linarith) (by omega)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith
theorem sc_lam_mul (hx0 : 0 < x) (n : ℕ) :
    x / (1 + x) ^ b * (1 + x) ^ (b + n) = x * (1 + x) ^ n := by
  have : (1 + x) ^ b ≠ 0 := by positivity
  rw [pow_add]; field_simp
theorem sc_O_bound (hb : 1 ≤ b) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) :
    (1 + x / 2) * (x / (1 + x) ^ b) * (1 + 3 * x / 2) ^ b < 3 * x / 2 := by
  have hR := sc_R_pow b x hb hx0 hx1 hbx
  have hy : 0 < 1 + 3 * x / 2 := by linarith
  have hpos : 0 < (1 + x) ^ b := by positivity
  have hposy : 0 < (1 + 3 * x / 2) ^ b := by positivity
  rw [div_pow] at hR
  rw [le_div_iff₀ hposy] at hR
  have e : (1 + x / 2) * (x / (1 + x) ^ b) * (1 + 3 * x / 2) ^ b =
      (1 + x / 2) * x * ((1 + 3 * x / 2) ^ b / (1 + x) ^ b) := by
    field_simp
  rw [e]
  have h2 : (1 + 3 * x / 2) ^ b / (1 + x) ^ b ≤ 4 / (3 + x) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    nlinarith
  calc (1 + x / 2) * x * ((1 + 3 * x / 2) ^ b / (1 + x) ^ b)
      ≤ (1 + x / 2) * x * (4 / (3 + x)) := by
        apply mul_le_mul_of_nonneg_left h2; positivity
    _ < 3 * x / 2 := by
        rw [show (1 + x / 2) * x * (4 / (3 + x)) = x * ((4 + 2 * x) / (3 + x)) by
          field_simp; ring]
        have : (4 + 2 * x) / (3 + x) < 3 / 2 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        nlinarith
theorem sc_eta_bound (hb : 1 ≤ b) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ b + 1) :
    1 + (1 / 3 + x / 2) * ((1 + 3 * x / 2) ^ j - 1) < (1 + x) ^ j := by
  have hR := sc_R_pow b x hb hx0 hx1 hbx
  set R : ℝ := (1 + x) / (1 + 3 * x / 2) with hRdef
  have hy : 0 < 1 + 3 * x / 2 := by linarith
  have hR0 : 0 < R := by positivity
  have hR1 : R ≤ 1 := by rw [hRdef, div_le_one hy]; linarith
  have hRj : R ^ b ≤ R ^ (j - 1) := pow_le_pow_of_le_one hR0.le hR1 (by omega)
  have gx : (1 + x) ^ j - 1 = x * ∑ r ∈ Finset.range j, (1 + x) ^ r := by
    have := geom_sum_mul (1 + x) j
    rw [← this]; ring
  have gy : (1 + 3 * x / 2) ^ j - 1 = (3 * x / 2) * ∑ r ∈ Finset.range j, (1 + 3 * x / 2) ^ r := by
    have := geom_sum_mul (1 + 3 * x / 2) j
    rw [← this]; ring
  have hterm : ∀ r ∈ Finset.range j, R ^ (j - 1) * (1 + 3 * x / 2) ^ r ≤ (1 + x) ^ r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have : (1 + x) ^ r = R ^ r * (1 + 3 * x / 2) ^ r := by
      rw [hRdef, div_pow]; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_of_le_one hR0.le hR1 (by omega)
  have hsum : R ^ (j - 1) * ∑ r ∈ Finset.range j, (1 + 3 * x / 2) ^ r ≤
      ∑ r ∈ Finset.range j, (1 + x) ^ r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hSy : 0 < ∑ r ∈ Finset.range j, (1 + 3 * x / 2) ^ r := by
    apply Finset.sum_pos (fun r _ => by positivity)
    exact ⟨0, Finset.mem_range.2 (by omega)⟩
  set Sy := ∑ r ∈ Finset.range j, (1 + 3 * x / 2) ^ r
  set Sx := ∑ r ∈ Finset.range j, (1 + x) ^ r
  have hfin : (1 / 3 + x / 2) * ((3 * x / 2) * Sy) < x * Sx := by
    have h1 : (3 + x) / 4 * Sy ≤ Sx := by
      calc (3 + x) / 4 * Sy ≤ R ^ (j - 1) * Sy := by
            apply mul_le_mul_of_nonneg_right (hR.trans hRj) hSy.le
        _ ≤ Sx := hsum
    have h2 : (1 / 3 + x / 2) * (3 * x / 2) < x * ((3 + x) / 4) := by nlinarith
    nlinarith
  rw [gy]
  linarith [gx, hfin]
end Scalar
theorem prod_le_pow_card_real {ι : Type} (s : Finset ι) (f : ι → ℝ) (n : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ n) : ∏ i ∈ s, f i ≤ n ^ s.card := by
  have := Finset.prod_le_prod h0 h
  simpa [Finset.prod_const] using this
theorem sc_C_rec (b : ℕ) (x : ℝ) (hb : 1 ≤ b) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) {ι : Type} (NB NR : Finset ι) (c o : ι → ℝ)
    (hc : ∀ j ∈ NB, 0 ≤ c j ∧ c j < x) (ho : ∀ j ∈ NR, 0 ≤ o j ∧ o j < 3 * x / 2)
    (hd : NB.card + NR.card ≤ b + 1) :
    x / (1 + x) ^ b * (∏ j ∈ NB, (1 + c j)) *
        (1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1)) ≤
      x / (1 + x) ^ b * (1 + x) ^ (NB.card + NR.card) ∧
    (1 ≤ NB.card + NR.card →
      x / (1 + x) ^ b * (∏ j ∈ NB, (1 + c j)) *
        (1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1)) <
      x / (1 + x) ^ b * (1 + x) ^ (NB.card + NR.card)) := by
  have hlam : 0 < x / (1 + x) ^ b := by positivity
  have hη : 0 < 1 / 3 + x / 2 := by positivity
  have hPB1 : 1 ≤ ∏ j ∈ NB, (1 + c j) :=
    Finset.one_le_prod (fun j hj => by linarith [(hc j hj).1])
  have hPR1 : 1 ≤ ∏ j ∈ NR, (1 + o j) :=
    Finset.one_le_prod (fun j hj => by linarith [(ho j hj).1])
  have hPB : ∏ j ∈ NB, (1 + c j) ≤ (1 + x) ^ NB.card :=
    prod_le_pow_card_real _ _ _ (fun j hj => by linarith [(hc j hj).1])
      (fun j hj => by linarith [(hc j hj).2])
  have hPBs : NB.Nonempty → ∏ j ∈ NB, (1 + c j) < (1 + x) ^ NB.card := by
    intro hne
    have := Finset.prod_lt_prod_of_nonempty (f := fun j => 1 + c j) (g := fun _ => 1 + x)
      (fun j hj => by linarith [(hc j hj).1]) (fun j hj => by linarith [(hc j hj).2]) hne
    simpa [Finset.prod_const] using this
  have hPR : ∏ j ∈ NR, (1 + o j) ≤ (1 + 3 * x / 2) ^ NR.card :=
    prod_le_pow_card_real _ _ _ (fun j hj => by linarith [(ho j hj).1])
      (fun j hj => by linarith [(ho j hj).2])
  have hBr : 1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1) ≤ (1 + x) ^ NR.card ∧
      (NR.Nonempty → 1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1) < (1 + x) ^ NR.card) := by
    rcases Nat.eq_zero_or_pos NR.card with h0 | hpos
    · have : NR = ∅ := Finset.card_eq_zero.1 h0
      subst this
      simp
    · have hS := sc_eta_bound b x hb hx0 hx1 hbx NR.card hpos (by omega)
      have h1 : 1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1) ≤
          1 + (1 / 3 + x / 2) * ((1 + 3 * x / 2) ^ NR.card - 1) := by
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hPR 1) hη.le
        linarith
      exact ⟨by linarith, fun _ => by linarith⟩
  have hBr0 : 0 < 1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1) := by
    have := mul_nonneg hη.le (sub_nonneg.2 hPR1); linarith
  have hPBpos : 0 < ∏ j ∈ NB, (1 + c j) := by linarith
  rw [pow_add]
  rw [mul_assoc (x / (1 + x) ^ b)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hlam.le
    exact mul_le_mul hPB hBr.1 hBr0.le (by positivity)
  · intro h1
    apply mul_lt_mul_of_pos_left _ hlam
    rcases Finset.eq_empty_or_nonempty NB with hB | hB
    · have hR : NR.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [hB] at h1
      calc (∏ j ∈ NB, (1 + c j)) * (1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1))
          < (∏ j ∈ NB, (1 + c j)) * (1 + x) ^ NR.card :=
            mul_lt_mul_of_pos_left (hBr.2 hR) hPBpos
        _ ≤ (1 + x) ^ NB.card * (1 + x) ^ NR.card :=
            mul_le_mul_of_nonneg_right hPB (by positivity)
    · calc (∏ j ∈ NB, (1 + c j)) * (1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1))
          < (1 + x) ^ NB.card * (1 + (1 / 3 + x / 2) * (∏ j ∈ NR, (1 + o j) - 1)) :=
            mul_lt_mul_of_pos_right (hPBs hB) hBr0
        _ ≤ (1 + x) ^ NB.card * (1 + x) ^ NR.card :=
            mul_le_mul_of_nonneg_left hBr.1 (by positivity)
theorem sc_O_rec (b : ℕ) (x : ℝ) (hb : 1 ≤ b) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) {ι : Type} (NB NR : Finset ι) (c o : ι → ℝ)
    (hc : ∀ j ∈ NB, 0 ≤ c j ∧ c j < x) (ho : ∀ j ∈ NR, 0 ≤ o j ∧ o j < 3 * x / 2)
    (hd : NB.card + NR.card ≤ b) :
    (1 + x / 2) * (x / (1 + x) ^ b) * ((∏ j ∈ NB, (1 + c j)) * ∏ j ∈ NR, (1 + o j)) <
      3 * x / 2 := by
  have hPB : ∏ j ∈ NB, (1 + c j) ≤ (1 + 3 * x / 2) ^ NB.card :=
    prod_le_pow_card_real _ _ _ (fun j hj => by linarith [(hc j hj).1])
      (fun j hj => by linarith [(hc j hj).2])
  have hPR : ∏ j ∈ NR, (1 + o j) ≤ (1 + 3 * x / 2) ^ NR.card :=
    prod_le_pow_card_real _ _ _ (fun j hj => by linarith [(ho j hj).1])
      (fun j hj => by linarith [(ho j hj).2])
  have hPR0 : 0 ≤ ∏ j ∈ NR, (1 + o j) :=
    Finset.prod_nonneg (fun j hj => by linarith [(ho j hj).1])
  have hprod : (∏ j ∈ NB, (1 + c j)) * ∏ j ∈ NR, (1 + o j) ≤ (1 + 3 * x / 2) ^ b := by
    calc (∏ j ∈ NB, (1 + c j)) * ∏ j ∈ NR, (1 + o j)
        ≤ (1 + 3 * x / 2) ^ NB.card * (1 + 3 * x / 2) ^ NR.card :=
          mul_le_mul hPB hPR hPR0 (by positivity)
      _ = (1 + 3 * x / 2) ^ (NB.card + NR.card) := by rw [pow_add]
      _ ≤ (1 + 3 * x / 2) ^ b := pow_le_pow_right₀ (by linarith) hd
  have := sc_O_bound b x hb hx0 hx1 hbx
  calc (1 + x / 2) * (x / (1 + x) ^ b) * ((∏ j ∈ NB, (1 + c j)) * ∏ j ∈ NR, (1 + o j))
      ≤ (1 + x / 2) * (x / (1 + x) ^ b) * (1 + 3 * x / 2) ^ b :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ < 3 * x / 2 := this
end SPE_CT
namespace SPE_CT
open SharpPauliEntanglement.Exact
variable {V : Type} [Fintype V] [DecidableEq V]
def pick (s : Finset V) (d : V) : V := if h : s.Nonempty then h.choose else d
theorem pick_mem {s : Finset V} (d : V) (h : s.Nonempty) : pick s d ∈ s := by
  unfold pick; rw [dif_pos h]; exact h.choose_spec
def gw (Δ : ℕ) (C : Finset V) : ℝ := if C.card ≥ 2 then eta Δ * alpha Δ ^ (C.card - 1) else 1
def wO (Δ : ℕ) (j : V) (C : Finset V) : ℝ := if j ∈ C then alpha Δ ^ C.card else gw Δ C
def weightO (A : SimpleGraph V) (Δ : ℕ) (U : Finset V) (j : V) : ℝ := compProd A U (wO Δ j)
theorem redWeight_eq (A : SimpleGraph V) (Δ : ℕ) (U : Finset V) :
    redWeight A Δ U = compProd A U (gw Δ) := rfl
section Defs
variable (G A : SimpleGraph V) (γ : Finset V) (u : V)
def rset (a : V) : Finset V :=
  (γ.erase u).filter (fun j => A.Adj u j ∧ Reach A (γ.erase u) j a)
def kset : Finset V := (γ.erase u).filter (fun a => (rset A γ u a).Nonempty)
def lset : Finset V := (γ.erase u).filter (fun a => ¬ (rset A γ u a).Nonempty)
def ownerR (a : V) : V := pick (rset A γ u a) u
def clus (a : V) : Finset V := (lset A γ u).filter (fun c => Reach G (lset A γ u) a c)
def redCand (a : V) : Finset V :=
  (γ.erase u).filter (fun j => A.Adj u j ∧
    ∃ c ∈ clus G A γ u a, ∃ d ∈ kset A γ u, ownerR A γ u d = j ∧ G.Adj c d)
def blueCand (a : V) : Finset V := (clus G A γ u a).filter (fun j => G.Adj u j)
def owner (a : V) : V :=
  if (rset A γ u a).Nonempty then ownerR A γ u a
  else if (redCand G A γ u a).Nonempty then pick (redCand G A γ u a) u
  else pick (blueCand G A γ u a) u
def piece (j : V) : Finset V := (γ.erase u).filter (fun a => owner G A γ u a = j)
def rho (j : V) : Finset V := (kset A γ u).filter (fun a => owner G A γ u a = j)
def lpart (j : V) : Finset V := (lset A γ u).filter (fun a => owner G A γ u a = j)
end Defs
section Lemmas
variable {G A : SimpleGraph V} {γ : Finset V} {u : V}
theorem mem_rset {a j : V} : j ∈ rset A γ u a ↔
    j ∈ γ.erase u ∧ A.Adj u j ∧ Reach A (γ.erase u) j a := by
  unfold rset; simp only [Finset.mem_filter]
theorem mem_kset {a : V} : a ∈ kset A γ u ↔ a ∈ γ.erase u ∧ (rset A γ u a).Nonempty := by
  unfold kset; simp only [Finset.mem_filter]
theorem mem_lset {a : V} : a ∈ lset A γ u ↔ a ∈ γ.erase u ∧ ¬ (rset A γ u a).Nonempty := by
  unfold lset; simp only [Finset.mem_filter]
theorem kset_union_lset : kset A γ u ∪ lset A γ u = γ.erase u := by
  ext a; rw [Finset.mem_union, mem_kset, mem_lset]; tauto
theorem disjoint_kset_lset : Disjoint (kset A γ u) (lset A γ u) := by
  rw [Finset.disjoint_left]; intro a h1 h2
  exact (mem_lset.1 h2).2 (mem_kset.1 h1).2
theorem u_notMem_kset : u ∉ kset A γ u := fun h => by simp [mem_kset] at h
theorem u_notMem_lset : u ∉ lset A γ u := fun h => by simp [mem_lset] at h
theorem rset_eq_of_reach {a c : V} (h : Reach A (γ.erase u) a c) :
    rset A γ u a = rset A γ u c := by
  ext j; rw [mem_rset, mem_rset]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, reach_trans h3 h⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, reach_trans h3 (reach_symm h)⟩
theorem ownerR_spec {a : V} (h : (rset A γ u a).Nonempty) :
    ownerR A γ u a ∈ γ.erase u ∧ A.Adj u (ownerR A γ u a) ∧
      Reach A (γ.erase u) (ownerR A γ u a) a :=
  mem_rset.1 (pick_mem u h)
theorem red_mem_kset {j : V} (hj : j ∈ γ.erase u) (hA : A.Adj u j) : j ∈ kset A γ u :=
  mem_kset.2 ⟨hj, ⟨j, mem_rset.2 ⟨hj, hA, reach_refl _ _ _⟩⟩⟩
theorem kset_closed {a b : V} (ha : a ∈ kset A γ u) (hb : b ∈ γ.erase u) (hab : A.Adj a b) :
    b ∈ kset A γ u := by
  have ha' := mem_kset.1 ha
  rw [mem_kset]
  refine ⟨hb, ?_⟩
  rw [← rset_eq_of_reach (reach_adj ha'.1 hb hab)]
  exact ha'.2
theorem no_A_kset_lset {a b : V} (ha : a ∈ kset A γ u) (hb : b ∈ lset A γ u) :
    ¬ A.Adj a b := fun h =>
  Finset.disjoint_left.1 disjoint_kset_lset (kset_closed ha (mem_lset.1 hb).1 h) hb
theorem no_A_u_lset {b : V} (hb : b ∈ lset A γ u) : ¬ A.Adj u b := fun h =>
  Finset.disjoint_left.1 disjoint_kset_lset (red_mem_kset (mem_lset.1 hb).1 h) hb
theorem owner_of_kset {a : V} (ha : a ∈ kset A γ u) :
    owner G A γ u a = ownerR A γ u a := by
  unfold owner; rw [if_pos (mem_kset.1 ha).2]
theorem owner_kset_spec {a : V} (ha : a ∈ kset A γ u) :
    owner G A γ u a ∈ γ.erase u ∧ A.Adj u (owner G A γ u a) ∧
      Reach A (γ.erase u) (owner G A γ u a) a := by
  rw [owner_of_kset ha]; exact ownerR_spec (mem_kset.1 ha).2
theorem mem_clus {a c : V} : c ∈ clus G A γ u a ↔ c ∈ lset A γ u ∧ Reach G (lset A γ u) a c := by
  unfold clus; simp only [Finset.mem_filter]
theorem clus_eq_of_reach {a c : V} (h : Reach G (lset A γ u) a c) :
    clus G A γ u a = clus G A γ u c := by
  ext e; rw [mem_clus, mem_clus]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, reach_trans (reach_symm h) h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, reach_trans h h2⟩
theorem owner_eq_of_clus {a c : V} (ha : a ∈ lset A γ u) (hc : c ∈ lset A γ u)
    (h : clus G A γ u a = clus G A γ u c) : owner G A γ u a = owner G A γ u c := by
  have hra := (mem_lset.1 ha).2
  have hrc := (mem_lset.1 hc).2
  have e1 : redCand G A γ u a = redCand G A γ u c := by unfold redCand; rw [h]
  have e2 : blueCand G A γ u a = blueCand G A γ u c := by unfold blueCand; rw [h]
  unfold owner; rw [if_neg hra, if_neg hrc, e1, e2]
theorem self_mem_clus {a : V} (ha : a ∈ lset A γ u) : a ∈ clus G A γ u a :=
  mem_clus.2 ⟨ha, reach_refl _ _ _⟩
theorem clus_subset_lset {a : V} : clus G A γ u a ⊆ lset A γ u := fun c hc => (mem_clus.1 hc).1
theorem owner_lset_spec (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) {a : V}
    (ha : a ∈ lset A γ u) :
    owner G A γ u a ∈ γ.erase u ∧ G.Adj u (owner G A γ u a) ∧
    ((A.Adj u (owner G A γ u a) ∧ ∃ c ∈ clus G A γ u a, ∃ d ∈ kset A γ u,
        ownerR A γ u d = owner G A γ u a ∧ G.Adj c d) ∨
      (¬ A.Adj u (owner G A γ u a) ∧ owner G A γ u a ∈ clus G A γ u a)) := by
  have hra := (mem_lset.1 ha).2
  by_cases hrc : (redCand G A γ u a).Nonempty
  · have hmem := pick_mem u hrc
    have e : owner G A γ u a = pick (redCand G A γ u a) u := by
      unfold owner; rw [if_neg hra, if_pos hrc]
    rw [e]
    unfold redCand at hmem
    rw [Finset.mem_filter] at hmem
    exact ⟨hmem.1, hred hmem.2.1, Or.inl hmem.2⟩
  · 
    have hbc : (blueCand G A γ u a).Nonempty := by
      have haγ : a ∈ γ := Finset.mem_of_mem_erase (mem_lset.1 ha).1
      have hreach := ((connectedSet_iff G γ).1 hγ).2 a haγ u hu
      have hun : u ∉ clus G A γ u a := fun h =>
        u_notMem_lset (clus_subset_lset h)
      obtain ⟨c, hc, d, hdγ, hdC, hcd⟩ := reach_exit hreach (self_mem_clus ha) hun
      by_cases hdu : d = u
      · subst hdu
        exact ⟨c, Finset.mem_filter.2 ⟨hc, hcd.symm⟩⟩
      · exfalso
        have hd' : d ∈ γ.erase u := Finset.mem_erase.2 ⟨hdu, hdγ⟩
        rw [← kset_union_lset, Finset.mem_union] at hd'
        rcases hd' with hdk | hdl
        · apply hrc
          refine ⟨ownerR A γ u d, ?_⟩
          have hs := ownerR_spec (mem_kset.1 hdk).2
          unfold redCand
          rw [Finset.mem_filter]
          exact ⟨hs.1, hs.2.1, c, hc, d, hdk, rfl, hcd⟩
        · apply hdC
          have hc' := mem_clus.1 hc
          exact mem_clus.2 ⟨hdl, reach_trans hc'.2 (reach_adj hc'.1 hdl hcd)⟩
    have hmem := pick_mem u hbc
    have e : owner G A γ u a = pick (blueCand G A γ u a) u := by
      unfold owner; rw [if_neg hra, if_neg hrc]
    rw [e]
    unfold blueCand at hmem
    rw [Finset.mem_filter] at hmem
    have hl := clus_subset_lset hmem.1
    exact ⟨(mem_lset.1 hl).1, hmem.2, Or.inr ⟨no_A_u_lset hl, hmem.1⟩⟩
theorem owner_spec (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) {a : V}
    (ha : a ∈ γ.erase u) : owner G A γ u a ∈ γ.erase u ∧ G.Adj u (owner G A γ u a) := by
  rw [← kset_union_lset, Finset.mem_union] at ha
  rcases ha with h | h
  · have := owner_kset_spec (G := G) h
    exact ⟨this.1, hred this.2.1⟩
  · have := owner_lset_spec hu hγ hred h
    exact ⟨this.1, this.2.1⟩
theorem mem_piece {j a : V} : a ∈ piece G A γ u j ↔ a ∈ γ.erase u ∧ owner G A γ u a = j := by
  unfold piece; simp only [Finset.mem_filter]
theorem mem_rho {j a : V} : a ∈ rho G A γ u j ↔ a ∈ kset A γ u ∧ owner G A γ u a = j := by
  unfold rho; simp only [Finset.mem_filter]
theorem mem_lpart {j a : V} : a ∈ lpart G A γ u j ↔ a ∈ lset A γ u ∧ owner G A γ u a = j := by
  unfold lpart; simp only [Finset.mem_filter]
theorem piece_eq (j : V) : piece G A γ u j = rho G A γ u j ∪ lpart G A γ u j := by
  ext a
  rw [Finset.mem_union, mem_piece, mem_rho, mem_lpart, ← kset_union_lset, Finset.mem_union]
  tauto
theorem disjoint_rho_lpart (j : V) : Disjoint (rho G A γ u j) (lpart G A γ u j) := by
  rw [Finset.disjoint_left]; intro a h1 h2
  exact Finset.disjoint_left.1 disjoint_kset_lset (mem_rho.1 h1).1 (mem_lpart.1 h2).1
theorem rho_reach {j a : V} (ha : a ∈ rho G A γ u j) :
    j ∈ rho G A γ u j ∧ Reach A (rho G A γ u j) j a := by
  have ha' := mem_rho.1 ha
  have hs := owner_kset_spec (G := G) ha'.1
  rw [ha'.2] at hs
  have hjk : j ∈ kset A γ u := red_mem_kset hs.1 hs.2.1
  have hsub : (γ.erase u).filter (fun c => Reach A (γ.erase u) j c) ⊆ rho G A γ u j := by
    intro c hc
    rw [Finset.mem_filter] at hc
    have e := rset_eq_of_reach hc.2
    have hck : c ∈ kset A γ u := by
      rw [mem_kset, ← e]; exact ⟨hc.1, (mem_kset.1 hjk).2⟩
    refine mem_rho.2 ⟨hck, ?_⟩
    rw [owner_of_kset hck, ownerR, ← e, ← ownerR, ← owner_of_kset (G := G) hjk]
    have e2 := rset_eq_of_reach hs.2.2
    rw [owner_of_kset hjk, ownerR, e2, ← ownerR, ← owner_of_kset (G := G) ha'.1, ha'.2]
  refine ⟨hsub (Finset.mem_filter.2 ⟨hs.1, reach_refl _ _ _⟩), ?_⟩
  exact reach_mono hsub (reach_within hs.2.2)
theorem clus_subset_lpart {a : V} (ha : a ∈ lset A γ u) :
    clus G A γ u a ⊆ lpart G A γ u (owner G A γ u a) := by
  intro c hc
  have hc' := mem_clus.1 hc
  refine mem_lpart.2 ⟨hc'.1, ?_⟩
  exact (owner_eq_of_clus ha hc'.1 (clus_eq_of_reach hc'.2)).symm
theorem reach_clus {a c : V} (hc : c ∈ clus G A γ u a) : Reach G (clus G A γ u a) a c :=
  reach_within (mem_clus.1 hc).2
theorem piece_conn (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) (j : V)
    (hne : (piece G A γ u j).Nonempty) :
    j ∈ piece G A γ u j ∧ ∀ a ∈ piece G A γ u j, Reach G (piece G A γ u j) j a := by
  have hsubρ : rho G A γ u j ⊆ piece G A γ u j := by rw [piece_eq]; exact Finset.subset_union_left
  have hsubL : lpart G A γ u j ⊆ piece G A γ u j := by rw [piece_eq]; exact Finset.subset_union_right
  have hL : ∀ a ∈ lpart G A γ u j, j ∈ piece G A γ u j ∧ Reach G (piece G A γ u j) j a := by
    intro a ha
    have ha' := mem_lpart.1 ha
    have hs := owner_lset_spec hu hγ hred ha'.1
    rw [ha'.2] at hs
    have hclus : clus G A γ u a ⊆ piece G A γ u j := by
      have := clus_subset_lpart (G := G) ha'.1
      rw [ha'.2] at this
      exact this.trans hsubL
    rcases hs.2.2 with ⟨hAj, c, hc, d, hdk, hdo, hcd⟩ | ⟨hAj, hjc⟩
    · have hdρ : d ∈ rho G A γ u j := mem_rho.2 ⟨hdk, by rw [owner_of_kset hdk, hdo]⟩
      obtain ⟨hjρ, hjd⟩ := rho_reach hdρ
      refine ⟨hsubρ hjρ, ?_⟩
      have h1 : Reach G (piece G A γ u j) j d := reach_mono hsubρ (reach_graph_mono hred hjd)
      have h2 : Reach G (piece G A γ u j) d c :=
        reach_adj (hsubρ hdρ) (hclus hc) hcd.symm
      have h3 : Reach G (piece G A γ u j) c a :=
        reach_mono hclus (reach_symm (reach_clus hc))
      exact reach_trans h1 (reach_trans h2 h3)
    · refine ⟨hclus hjc, ?_⟩
      exact reach_mono hclus (reach_symm (reach_clus hjc))
  obtain ⟨a0, ha0⟩ := hne
  rw [piece_eq, Finset.mem_union] at ha0
  have hj : j ∈ piece G A γ u j := by
    rcases ha0 with h | h
    · exact hsubρ (rho_reach h).1
    · exact (hL a0 h).1
  refine ⟨hj, ?_⟩
  intro a ha
  rw [piece_eq, Finset.mem_union] at ha
  rcases ha with h | h
  · exact reach_mono hsubρ (reach_graph_mono hred (rho_reach h).2)
  · exact (hL a h).2
theorem piece_subset (j : V) : piece G A γ u j ⊆ γ.erase u := Finset.filter_subset _ _
theorem piece_nbr (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) {j : V}
    (hne : (piece G A γ u j).Nonempty) : j ∈ γ.erase u ∧ G.Adj u j := by
  obtain ⟨a, ha⟩ := hne
  have ha' := mem_piece.1 ha
  have := owner_spec hu hγ hred ha'.1
  rw [ha'.2] at this
  exact this
theorem rho_empty_of_blue {j : V} (hj : ¬ A.Adj u j) : rho G A γ u j = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  have ha' := mem_rho.1 ha
  have := (owner_kset_spec (G := G) ha'.1).2.1
  rw [ha'.2] at this
  exact hj this
theorem j_notMem_lset_of_red {j : V} (hj : A.Adj u j) : j ∉ lset A γ u :=
  fun h => no_A_u_lset h hj
theorem gamma_eq (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) :
    γ = insert u (Finset.univ.biUnion (fun j => piece G A γ u j)) := by
  ext a
  rw [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro ha
    by_cases hau : a = u
    · exact Or.inl hau
    · right
      exact ⟨owner G A γ u a, Finset.mem_univ _,
        mem_piece.2 ⟨Finset.mem_erase.2 ⟨hau, ha⟩, rfl⟩⟩
  · rintro (rfl | ⟨j, -, hj⟩)
    · exact hu
    · exact Finset.mem_of_mem_erase (mem_piece.1 hj).1
theorem kset_conn (hu : u ∈ γ) (hred : A ≤ G) :
    ConnectedSet A (insert u (kset A γ u)) := by
  refine connectedSet_of_root A _ u (Finset.mem_insert_self _ _) ?_
  intro a ha
  rcases Finset.mem_insert.1 ha with rfl | hak
  · exact reach_refl _ _ _
  · have hs := ownerR_spec (mem_kset.1 hak).2
    set j := ownerR A γ u a
    have hjk : j ∈ kset A γ u := red_mem_kset hs.1 hs.2.1
    have hsub : (γ.erase u).filter (fun c => Reach A (γ.erase u) j c) ⊆ insert u (kset A γ u) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      apply Finset.mem_insert_of_mem
      rw [mem_kset, ← rset_eq_of_reach hc.2]
      exact ⟨hc.1, (mem_kset.1 hjk).2⟩
    exact reach_trans (reach_adj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hjk) hs.2.1)
      (reach_mono hsub (reach_within hs.2.2))
theorem gamma_split (hu : u ∈ γ) :
    γ = insert u (kset A γ u) ∪ lset A γ u := by
  rw [Finset.insert_union, kset_union_lset, Finset.insert_erase hu]
theorem compProd_gamma (hu : u ∈ γ) (hred : A ≤ G) (φ : Finset V → ℝ) :
    compProd A γ φ = φ (insert u (kset A γ u)) * compProd A (lset A γ u) φ := by
  conv_lhs => rw [gamma_split (A := A) hu]
  rw [compProd_union, compProd_connected (kset_conn (G := G) hu hred)]
  · rw [Finset.disjoint_left]
    intro a h1 h2
    rcases Finset.mem_insert.1 h1 with rfl | h
    · exact u_notMem_lset h2
    · exact Finset.disjoint_left.1 disjoint_kset_lset h h2
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact no_A_u_lset hb
    · exact no_A_kset_lset h hb
theorem compProd_lset_fiber (hred : A ≤ G) (φ : Finset V → ℝ) :
    compProd A (lset A γ u) φ = ∏ j, compProd A (lpart G A γ u j) φ := by
  rw [compProd_fiber (lset A γ u) (owner G A γ u)]
  · rfl
  · intro a ha b hb hab
    exact owner_eq_of_clus ha hb (clus_eq_of_reach (reach_adj ha hb (hred hab)))
theorem pw_piece (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) (Δ : ℕ) (j : V) :
    (if A.Adj u j then weightO A Δ (piece G A γ u j) j else redWeight A Δ (piece G A γ u j)) =
      alpha Δ ^ (rho G A γ u j).card * redWeight A Δ (lpart G A γ u j) := by
  have hsep : ∀ a ∈ rho G A γ u j, ∀ b ∈ lpart G A γ u j, ¬ A.Adj a b :=
    fun a ha b hb => no_A_kset_lset (mem_rho.1 ha).1 (mem_lpart.1 hb).1
  split_ifs with hj
  · unfold weightO
    rw [piece_eq, compProd_union (disjoint_rho_lpart j) hsep, redWeight_eq]
    congr 1
    · rcases Finset.eq_empty_or_nonempty (rho G A γ u j) with h | h
      · rw [h, compProd_empty, Finset.card_empty, pow_zero]
      · obtain ⟨a, ha⟩ := h
        have hr := rho_reach ha
        have hc : ConnectedSet A (rho G A γ u j) :=
          connectedSet_of_root A _ j hr.1 (fun c hc => (rho_reach hc).2)
        rw [compProd_connected hc]
        unfold wO; rw [if_pos hr.1]
    · apply compProd_congr
      intro C hC
      unfold wO
      rw [if_neg]
      intro hjC
      exact j_notMem_lset_of_red hj (mem_lpart.1 (hC hjC)).1
  · rw [rho_empty_of_blue hj, Finset.card_empty, pow_zero, one_mul, piece_eq,
      rho_empty_of_blue hj, Finset.empty_union]
theorem card_gamma (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) :
    γ.card = 1 + ∑ j, (piece G A γ u j).card := by
  have h1 : (γ.erase u).card = ∑ j, (piece G A γ u j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := owner G A γ u) (t := Finset.univ)
      (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    rfl
  rw [← h1, Finset.card_erase_of_mem hu]
  have := Finset.card_pos.2 ⟨u, hu⟩
  omega
theorem card_kset : (kset A γ u).card = ∑ j, (rho G A γ u j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := owner G A γ u) (t := Finset.univ)
    (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  rfl
theorem fac_iff (hu : u ∈ γ) (hγ : ConnectedSet G γ) (hred : A ≤ G) :
    (∀ j, A.Adj u j → piece G A γ u j = ∅) ↔ kset A γ u = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hs := owner_kset_spec (G := G) ha
    have := h _ hs.2.1
    have hap : a ∈ piece G A γ u (owner G A γ u a) :=
      mem_piece.2 ⟨(mem_kset.1 ha).1, rfl⟩
    rw [this] at hap
    exact Finset.notMem_empty _ hap
  · intro h j hj
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have ha' := mem_piece.1 ha
    have hal : a ∈ lset A γ u := by
      have := ha'.1
      rw [← kset_union_lset, h, Finset.empty_union] at this
      exact this
    have hs := owner_lset_spec hu hγ hred hal
    rw [ha'.2] at hs
    rcases hs.2.2 with ⟨_, c, _, d, hd, _⟩ | ⟨hb, _⟩
    · rw [h] at hd; exact Finset.notMem_empty _ hd
    · exact hb hj
end Lemmas
end SPE_CT
namespace SPE_CT
open SharpPauliEntanglement.Exact
variable {V : Type} [Fintype V] [DecidableEq V]
def cSum (G A : SimpleGraph V) (Δ : ℕ) (S : Finset V) (v : V) (lam : ℝ) : ℝ :=
  ∑ U ∈ S.powerset.filter (fun U => v ∈ U ∧ ConnectedSet G U), lam ^ U.card * redWeight A Δ U
def oSum (G A : SimpleGraph V) (Δ : ℕ) (S : Finset V) (v : V) (lam : ℝ) : ℝ :=
  ∑ U ∈ S.powerset.filter (fun U => v ∈ U ∧ ConnectedSet G U), lam ^ U.card * weightO A Δ U v
theorem connectedSum_eq_cSum (G A : SimpleGraph V) (Δ : ℕ) (S : Finset V) (v : V) (lam : ℝ) :
    connectedSum G A Δ S v lam = cSum G A Δ S v lam := by
  unfold connectedSum cSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext U; simp only [Finset.mem_filter]
theorem gw_nonneg (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ) (C : Finset V) : 0 ≤ gw Δ C := by
  unfold gw; split_ifs
  · exact mul_nonneg hη (pow_nonneg hα _)
  · exact zero_le_one
theorem wO_nonneg (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ) (j : V) (C : Finset V) :
    0 ≤ wO Δ j C := by
  unfold wO; split_ifs
  · exact pow_nonneg hα _
  · exact gw_nonneg Δ hη hα C
theorem redWeight_nonneg' (A : SimpleGraph V) (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ)
    (U : Finset V) : 0 ≤ redWeight A Δ U := by
  rw [redWeight_eq]; exact compProd_nonneg _ _ (gw_nonneg Δ hη hα)
theorem weightO_nonneg (A : SimpleGraph V) (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ)
    (U : Finset V) (j : V) : 0 ≤ weightO A Δ U j :=
  compProd_nonneg _ _ (wO_nonneg Δ hη hα j)
section Rec
variable (G A : SimpleGraph V) (Δ : ℕ) (lam : ℝ) (T : Finset V) (u : V)
def nbrs : Finset V := (T.erase u).filter (fun j => G.Adj u j)
def fP (j : V) (P : Finset V) : ℝ :=
  lam ^ P.card * (if A.Adj u j then weightO A Δ P j else redWeight A Δ P)
def Dj (j : V) : Finset (Finset V) :=
  if j ∈ nbrs G T u then
    insert ∅ ((T.erase u).powerset.filter (fun P => j ∈ P ∧ ConnectedSet G P))
  else {∅}
def Djr (j : V) : Finset (Finset V) := if A.Adj u j then {∅} else Dj G T u j
def Fac (φ : V → Finset V) : ℝ := if (∀ j, A.Adj u j → φ j = ∅) then 1 else eta Δ
end Rec
theorem fP_empty (G A : SimpleGraph V) (Δ : ℕ) (lam : ℝ) (u j : V) :
    fP A Δ lam u j ∅ = 1 := by
  unfold fP weightO
  rw [compProd_empty, redWeight_eq, compProd_empty]
  simp
theorem sum_Dj (G A : SimpleGraph V) (Δ : ℕ) (lam : ℝ) (T : Finset V) (u j : V) :
    ∑ P ∈ Dj G T u j, fP A Δ lam u j P =
      if j ∈ nbrs G T u then
        1 + (if A.Adj u j then oSum G A Δ (T.erase u) j lam else cSum G A Δ (T.erase u) j lam)
      else 1 := by
  unfold Dj
  split_ifs with h1 h2
  · rw [Finset.sum_insert, fP_empty G]
    · congr 1
      unfold oSum fP
      apply Finset.sum_congr rfl
      intro P _
      rw [if_pos h2]
    · intro h; simp at h
  · rw [Finset.sum_insert, fP_empty G]
    · congr 1
      unfold cSum fP
      apply Finset.sum_congr rfl
      intro P _
      rw [if_neg h2]
    · intro h; simp at h
  · rw [Finset.sum_singleton, fP_empty G]
theorem sum_Djr (G A : SimpleGraph V) (Δ : ℕ) (lam : ℝ) (T : Finset V) (u j : V) :
    ∑ P ∈ Djr G A T u j, fP A Δ lam u j P =
      if j ∈ nbrs G T u ∧ ¬ A.Adj u j then 1 + cSum G A Δ (T.erase u) j lam else 1 := by
  unfold Djr
  split_ifs with h1 h2 h2
  · exact absurd h1 h2.2
  · rw [Finset.sum_singleton, fP_empty G]
  · rw [sum_Dj, if_pos h2.1, if_neg h2.2]
  · rw [sum_Dj]
    split_ifs with h3
    · exact absurd ⟨h3, h1⟩ h2
    · rfl
theorem rec_bound (G A : SimpleGraph V) (hred : A ≤ G) (Δ : ℕ) (hη : 0 ≤ eta Δ)
    (hα : 0 ≤ alpha Δ) (lam : ℝ) (hlam : 0 ≤ lam) (T : Finset V) (u : V) :
    cSum G A Δ T u lam ≤
      lam * (∏ j ∈ (nbrs G T u).filter (fun j => ¬ A.Adj u j),
          (1 + cSum G A Δ (T.erase u) j lam)) *
        (1 + eta Δ * (∏ j ∈ (nbrs G T u).filter (fun j => A.Adj u j),
          (1 + oSum G A Δ (T.erase u) j lam) - 1)) ∧
    oSum G A Δ T u lam ≤
      alpha Δ * lam * ((∏ j ∈ (nbrs G T u).filter (fun j => ¬ A.Adj u j),
          (1 + cSum G A Δ (T.erase u) j lam)) *
        ∏ j ∈ (nbrs G T u).filter (fun j => A.Adj u j), (1 + oSum G A Δ (T.erase u) j lam)) := by
  classical
  set S := T.powerset.filter (fun γ => u ∈ γ ∧ ConnectedSet G γ) with hS
  set D := Fintype.piFinset (Dj G T u) with hD
  set D' := Fintype.piFinset (Djr G A T u) with hD'
  set Φ : Finset V → V → Finset V := fun γ j => piece G A γ u j with hΦ
  set f := fP A Δ lam u with hf
  have hmemS : ∀ γ ∈ S, γ ⊆ T ∧ u ∈ γ ∧ ConnectedSet G γ := by
    intro γ hγ
    rw [hS, Finset.mem_filter, Finset.mem_powerset] at hγ
    exact ⟨hγ.1, hγ.2.1, hγ.2.2⟩
  have hmapD : ∀ γ ∈ S, Φ γ ∈ D := by
    intro γ hγ
    obtain ⟨hγT, hu, hγc⟩ := hmemS γ hγ
    rw [hD, Fintype.mem_piFinset]
    intro j
    unfold Dj
    rcases Finset.eq_empty_or_nonempty (piece G A γ u j) with he | hne
    · simp only [hΦ, he]
      split_ifs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_singleton_self _
    · have hnb := piece_nbr hu hγc hred hne
      have hj : j ∈ nbrs G T u := by
        unfold nbrs
        rw [Finset.mem_filter]
        exact ⟨Finset.erase_subset_erase u hγT hnb.1, hnb.2⟩
      rw [if_pos hj]
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter, Finset.mem_powerset]
      obtain ⟨hjp, hreach⟩ := piece_conn hu hγc hred j hne
      refine ⟨(piece_subset j).trans (Finset.erase_subset_erase u hγT), hjp, ?_⟩
      exact connectedSet_of_root G _ j hjp hreach
  have hinj : Set.InjOn Φ S := by
    intro γ₁ h₁ γ₂ h₂ heq
    have e1 := gamma_eq (A := A) (hmemS γ₁ h₁).2.1 (hmemS γ₁ h₁).2.2 hred
    have e2 := gamma_eq (A := A) (hmemS γ₂ h₂).2.1 (hmemS γ₂ h₂).2.2 hred
    rw [e1, e2]
    have : ∀ j, piece G A γ₁ u j = piece G A γ₂ u j := fun j => congrFun heq j
    simp only [this]
  have hprod : ∀ γ ∈ S, ∏ j, f j (Φ γ j) =
      lam ^ (γ.card - 1) * alpha Δ ^ (kset A γ u).card * redWeight A Δ (lset A γ u) := by
    intro γ hγ
    obtain ⟨hγT, hu, hγc⟩ := hmemS γ hγ
    have hpw := pw_piece hu hγc hred Δ
    simp only [hf, hΦ, fP]
    simp only [hpw]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, ← card_kset, card_gamma hu hγc hred, Nat.add_sub_cancel_left,
      redWeight_eq A Δ (lset A γ u), compProd_lset_fiber hred]
    simp only [redWeight_eq]
    ring
  have hcardpos : ∀ γ ∈ S, 1 ≤ γ.card := fun γ hγ =>
    Finset.card_pos.2 ⟨u, (hmemS γ hγ).2.1⟩
  have hwC : ∀ γ ∈ S, lam ^ γ.card * redWeight A Δ γ = lam * Fac A Δ u (Φ γ) * ∏ j, f j (Φ γ j) := by
    intro γ hγ
    obtain ⟨hγT, hu, hγc⟩ := hmemS γ hγ
    rw [hprod γ hγ, redWeight_eq, compProd_gamma hu hred, ← redWeight_eq]
    have hfac : Fac A Δ u (Φ γ) = if kset A γ u = ∅ then 1 else eta Δ := by
      unfold Fac
      simp only [hΦ]
      have hfi := fac_iff (G := G) (A := A) hu hγc hred
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hfi.1 h1) h2
      · exact absurd (hfi.2 h2) h1
      · rfl
    rw [hfac]
    have hc := hcardpos γ hγ
    have hpow : lam ^ γ.card = lam * lam ^ (γ.card - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    unfold gw
    rw [Finset.card_insert_of_notMem u_notMem_kset]
    split_ifs with h1 h2 h2
    · rw [h2] at h1; simp at h1
    · have : (kset A γ u).card + 1 - 1 = (kset A γ u).card := by omega
      rw [this]; ring
    · rw [h2]; simp; ring
    · exfalso; apply h1
      have : (kset A γ u).card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
      omega
  have hwO : ∀ γ ∈ S, lam ^ γ.card * weightO A Δ γ u = alpha Δ * lam * ∏ j, f j (Φ γ j) := by
    intro γ hγ
    obtain ⟨hγT, hu, hγc⟩ := hmemS γ hγ
    rw [hprod γ hγ]
    unfold weightO
    rw [compProd_gamma hu hred]
    have hl : compProd A (lset A γ u) (wO Δ u) = redWeight A Δ (lset A γ u) := by
      rw [redWeight_eq]
      apply compProd_congr
      intro C hC
      unfold wO
      rw [if_neg (fun h => u_notMem_lset (hC h))]
    rw [hl]
    unfold wO
    rw [if_pos (Finset.mem_insert_self _ _), Finset.card_insert_of_notMem u_notMem_kset]
    have hc := hcardpos γ hγ
    have hpow : lam ^ γ.card = lam * lam ^ (γ.card - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow, pow_succ]
    ring
  have hfnn : ∀ j P, 0 ≤ f j P := by
    intro j P
    simp only [hf, fP]
    apply mul_nonneg (pow_nonneg hlam _)
    split_ifs
    · exact weightO_nonneg A Δ hη hα P j
    · exact redWeight_nonneg' A Δ hη hα P
  have hFacnn : ∀ φ, 0 ≤ Fac A Δ u φ := by
    intro φ; unfold Fac; split_ifs
    · exact zero_le_one
    · exact hη
  have hbound : ∀ H : (V → Finset V) → ℝ, (∀ φ, 0 ≤ H φ) →
      ∑ γ ∈ S, H (Φ γ) ≤ ∑ φ ∈ D, H φ := by
    intro H hH
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro φ hφ
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hφ
      exact hmapD γ hγ
    · intro φ _ _; exact hH φ
  have hsumD : ∑ φ ∈ D, ∏ j, f j (φ j) =
      (∏ j ∈ (nbrs G T u).filter (fun j => ¬ A.Adj u j), (1 + cSum G A Δ (T.erase u) j lam)) *
        ∏ j ∈ (nbrs G T u).filter (fun j => A.Adj u j), (1 + oSum G A Δ (T.erase u) j lam) := by
    rw [hD, ← Finset.prod_univ_sum]
    simp only [hf, sum_Dj]
    rw [← Finset.prod_filter]
    have hN : Finset.univ.filter (fun j => j ∈ nbrs G T u) = nbrs G T u := by ext; simp
    rw [hN, ← Finset.prod_filter_mul_prod_filter_not (nbrs G T u) (fun j => A.Adj u j), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [if_neg hj.2]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [if_pos hj.2]
  have hsumD' : ∑ φ ∈ D', ∏ j, f j (φ j) =
      ∏ j ∈ (nbrs G T u).filter (fun j => ¬ A.Adj u j), (1 + cSum G A Δ (T.erase u) j lam) := by
    rw [hD', ← Finset.prod_univ_sum]
    simp only [hf, sum_Djr]
    rw [← Finset.prod_filter]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j; simp [Finset.mem_filter]
  have hDfilt : D.filter (fun φ => ∀ j, A.Adj u j → φ j = ∅) = D' := by
    ext φ
    simp only [hD, hD', Finset.mem_filter, Fintype.mem_piFinset, Djr]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with h
      · rw [h2 j h]; exact Finset.mem_singleton_self _
      · exact h1 j
    · intro h
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · have := h j
        split_ifs at this with hA
        · rw [Finset.mem_singleton.1 this]; unfold Dj; split_ifs
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_singleton_self _
        · exact this
      · have := h j; rw [if_pos hj] at this; exact Finset.mem_singleton.1 this
  constructor
  · calc cSum G A Δ T u lam = ∑ γ ∈ S, lam * Fac A Δ u (Φ γ) * ∏ j, f j (Φ γ j) := by
          unfold cSum; exact Finset.sum_congr rfl hwC
      _ ≤ ∑ φ ∈ D, lam * Fac A Δ u φ * ∏ j, f j (φ j) :=
          hbound (fun φ => lam * Fac A Δ u φ * ∏ j, f j (φ j))
            (fun φ => mul_nonneg (mul_nonneg hlam (hFacnn φ))
              (Finset.prod_nonneg fun j _ => hfnn j _))
      _ = lam * (eta Δ * ∑ φ ∈ D, ∏ j, f j (φ j) + (1 - eta Δ) * ∑ φ ∈ D', ∏ j, f j (φ j)) := by
          rw [← hDfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro φ _
          unfold Fac; split_ifs <;> ring
      _ = _ := by rw [hsumD, hsumD']; ring
  · calc oSum G A Δ T u lam = ∑ γ ∈ S, alpha Δ * lam * ∏ j, f j (Φ γ j) := by
          unfold oSum; exact Finset.sum_congr rfl hwO
      _ ≤ ∑ φ ∈ D, alpha Δ * lam * ∏ j, f j (φ j) :=
          hbound (fun φ => alpha Δ * lam * ∏ j, f j (φ j))
            (fun φ => mul_nonneg (mul_nonneg hα hlam) (Finset.prod_nonneg fun j _ => hfnn j _))
      _ = _ := by rw [← Finset.mul_sum, hsumD]
end SPE_CT
namespace SPE_CT
open SharpPauliEntanglement.Exact
variable {V : Type} [Fintype V] [DecidableEq V]
theorem cSum_nonneg (G A : SimpleGraph V) (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ)
    (T : Finset V) (u : V) (lam : ℝ) (hlam : 0 ≤ lam) : 0 ≤ cSum G A Δ T u lam :=
  Finset.sum_nonneg fun U _ => mul_nonneg (pow_nonneg hlam _) (redWeight_nonneg' A Δ hη hα U)
theorem oSum_nonneg (G A : SimpleGraph V) (Δ : ℕ) (hη : 0 ≤ eta Δ) (hα : 0 ≤ alpha Δ)
    (T : Finset V) (u : V) (lam : ℝ) (hlam : 0 ≤ lam) : 0 ≤ oSum G A Δ T u lam :=
  Finset.sum_nonneg fun U _ => mul_nonneg (pow_nonneg hlam _) (weightO_nonneg A Δ hη hα U u)
theorem card_nbrs (G A : SimpleGraph V) (T : Finset V) (u : V) :
    ((nbrs G T u).filter (fun j => ¬ A.Adj u j)).card +
      ((nbrs G T u).filter (fun j => A.Adj u j)).card = (nbrs G T u).card := by
  rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
theorem child_deg (G : SimpleGraph V) (b : ℕ) (hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ b + 1)
    (T : Finset V) (u j : V) (hj : j ∈ nbrs G T u) : (nbrs G (T.erase u) j).card ≤ b := by
  unfold nbrs at hj ⊢
  rw [Finset.mem_filter] at hj
  have hsub : ((T.erase u).erase j).filter (fun k => G.Adj j k) ⊆
      (Finset.univ.filter (G.Adj j)).erase u := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.2.1, hk.2⟩
  have hu : u ∈ Finset.univ.filter (G.Adj j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj.2.symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at h1
  have h2 := hdeg j
  omega
theorem sums_zero (G A : SimpleGraph V) (Δ : ℕ) (T : Finset V) (u : V) (lam : ℝ) (hu : u ∉ T) :
    cSum G A Δ T u lam = 0 ∧ oSum G A Δ T u lam = 0 := by
  have hfe : T.powerset.filter (fun U => u ∈ U ∧ ConnectedSet G U) = ∅ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; exact absurd (h1 h2) hu
  unfold cSum oSum
  rw [hfe, Finset.sum_empty, Finset.sum_empty]; exact ⟨rfl, rfl⟩
section Main
variable (G A : SimpleGraph V) (hred : A ≤ G) (Δ b : ℕ) (x : ℝ) (hb : 1 ≤ b) (hx0 : 0 < x)
  (hx1 : x < 1 / 2) (hbx : 2 * (b : ℝ) * x = 1 - x ^ 2) (hal : alpha Δ = 1 + x / 2)
  (het : eta Δ = 1 / 3 + x / 2)
include hred hb hx0 hx1 hbx hal het in
theorem step (T : Finset V) (u : V)
    (hch : ∀ j ∈ nbrs G T u, cSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < x ∧
      oSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < 3 * x / 2)
    (hN : (nbrs G T u).card ≤ b + 1) :
    cSum G A Δ T u (x / (1 + x) ^ b) ≤ x / (1 + x) ^ b * (1 + x) ^ (nbrs G T u).card ∧
    (1 ≤ (nbrs G T u).card →
      cSum G A Δ T u (x / (1 + x) ^ b) < x / (1 + x) ^ b * (1 + x) ^ (nbrs G T u).card) ∧
    ((nbrs G T u).card ≤ b → oSum G A Δ T u (x / (1 + x) ^ b) < 3 * x / 2) := by
  have hη : 0 ≤ eta Δ := by rw [het]; positivity
  have hα : 0 ≤ alpha Δ := by rw [hal]; positivity
  have hlam : 0 ≤ x / (1 + x) ^ b := by positivity
  obtain ⟨hC, hO⟩ := rec_bound G A hred Δ hη hα _ hlam T u
  rw [het] at hC
  rw [hal] at hO
  have hc : ∀ j ∈ (nbrs G T u).filter (fun j => ¬ A.Adj u j),
      0 ≤ cSum G A Δ (T.erase u) j (x / (1 + x) ^ b) ∧
        cSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < x := fun j hj =>
    ⟨cSum_nonneg G A Δ hη hα _ _ _ hlam, (hch j (Finset.mem_filter.1 hj).1).1⟩
  have ho : ∀ j ∈ (nbrs G T u).filter (fun j => A.Adj u j),
      0 ≤ oSum G A Δ (T.erase u) j (x / (1 + x) ^ b) ∧
        oSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < 3 * x / 2 := fun j hj =>
    ⟨oSum_nonneg G A Δ hη hα _ _ _ hlam, (hch j (Finset.mem_filter.1 hj).1).2⟩
  have hcard := card_nbrs G A T u
  obtain ⟨r1, r2⟩ := sc_C_rec b x hb hx0 hx1 hbx _ _ _ _ hc ho (by omega)
  rw [hcard] at r1 r2
  refine ⟨hC.trans r1, fun h => lt_of_le_of_lt hC (r2 h), fun h => ?_⟩
  exact lt_of_le_of_lt hO (sc_O_rec b x hb hx0 hx1 hbx _ _ _ _ hc ho (by omega))
include hred hb hx0 hx1 hbx hal het in
theorem induct (hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ b + 1) (n : ℕ) :
    ∀ T : Finset V, T.card ≤ n → ∀ u, (nbrs G T u).card ≤ b →
      cSum G A Δ T u (x / (1 + x) ^ b) < x ∧ oSum G A Δ T u (x / (1 + x) ^ b) < 3 * x / 2 := by
  induction n with
  | zero =>
    intro T hT u _
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hT0
    obtain ⟨e1, e2⟩ := sums_zero G A Δ ∅ u (x / (1 + x) ^ b) (Finset.notMem_empty u)
    rw [e1, e2]; constructor <;> linarith
  | succ n ih =>
    intro T hT u hN
    by_cases huT : u ∈ T
    swap
    · obtain ⟨e1, e2⟩ := sums_zero G A Δ T u (x / (1 + x) ^ b) huT
      rw [e1, e2]; constructor <;> linarith
    have hch : ∀ j ∈ nbrs G T u, cSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < x ∧
        oSum G A Δ (T.erase u) j (x / (1 + x) ^ b) < 3 * x / 2 := by
      intro j hj
      have hjT : j ∈ T.erase u := (Finset.mem_filter.1 hj).1
      have hc : (T.erase u).card ≤ n := by
        have := Finset.card_erase_of_mem huT
        have : 1 ≤ T.card := Finset.card_pos.2 ⟨u, huT⟩
        omega
      exact ih (T.erase u) hc j (child_deg G b hdeg T u j hj)
    obtain ⟨s1, s2, s3⟩ := step G A hred Δ b x hb hx0 hx1 hbx hal het T u hch (by omega)
    refine ⟨?_, s3 hN⟩
    rcases Nat.eq_zero_or_pos (nbrs G T u).card with h0 | hpos
    · rw [h0, pow_zero, mul_one] at s1
      exact lt_of_le_of_lt s1 (sc_lam_lt b x hb hx0)
    · have h2 := s2 hpos
      have h3 : x / (1 + x) ^ b * (1 + x) ^ (nbrs G T u).card ≤ x / (1 + x) ^ b * (1 + x) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hN) (by positivity)
      have h4 : x / (1 + x) ^ b * (1 + x) ^ b = x := by
        have := sc_lam_mul b x hx0 0; simpa using this
      linarith
end Main
end SPE_CT
namespace SPE_CT
open SharpPauliEntanglement.Exact
theorem final_generic {V : Type} [Fintype V] [DecidableEq V] (G A : SimpleGraph V) (hred : A ≤ G)
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdegree : DegreeBound G Δ) :
    treeActivity Δ = criticalX Δ / (1 + criticalX Δ) ^ (Δ - 1) ∧
    ∀ v : V,
      (degree G v ≤ Δ - 1 →
        connectedSum G A Δ Finset.univ v (treeActivity Δ) ≤ criticalX Δ) ∧
      (degree G v = (Δ - 1) + 1 →
        connectedSum G A Δ Finset.univ v (treeActivity Δ) <
          criticalX Δ * (1 + criticalX Δ)) := by
  obtain ⟨hx0, hxs, hbx, -, -, -, -, -⟩ := threshold_params Δ hΔ
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx1 : criticalX Δ < 1 / 2 := by linarith
  have hb : 1 ≤ Δ - 1 := by omega
  have htA : treeActivity Δ = criticalX Δ / (1 + criticalX Δ) ^ (Δ - 1) := by
    have h1 : (1 - criticalX Δ) ≠ 0 := by linarith
    have h2 : (1 + criticalX Δ) ≠ 0 := by linarith
    unfold treeActivity criticalT
    rw [div_pow]
    field_simp
  have hal : alpha Δ = 1 + criticalX Δ / 2 := rfl
  have het : eta Δ = 1 / 3 + criticalX Δ / 2 := rfl
  have hdegv : ∀ v, degree G v = (Finset.univ.filter (G.Adj v)).card := by
    intro v; unfold degree; congr 1
  have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ (Δ - 1) + 1 := by
    intro v; rw [← hdegv]; have := hdegree v; omega
  have hnb : ∀ v, (nbrs G Finset.univ v).card = degree G v := by
    intro v; rw [hdegv]; congr 1
    ext w
    simp only [nbrs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(G.ne_of_adj h).symm, h⟩
  refine ⟨htA, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [connectedSum_eq_cSum, htA]
    exact le_of_lt (induct G A hred Δ (Δ - 1) (criticalX Δ) hb hx0 hx1 hbx hal het hdeg
      Finset.univ.card Finset.univ le_rfl v (by rw [hnb]; exact hv)).1
  · rw [connectedSum_eq_cSum, htA]
    have hch : ∀ j ∈ nbrs G Finset.univ v,
        cSum G A Δ (Finset.univ.erase v) j (criticalX Δ / (1 + criticalX Δ) ^ (Δ - 1)) < criticalX Δ ∧
        oSum G A Δ (Finset.univ.erase v) j (criticalX Δ / (1 + criticalX Δ) ^ (Δ - 1)) <
          3 * criticalX Δ / 2 := fun j hj =>
      induct G A hred Δ (Δ - 1) (criticalX Δ) hb hx0 hx1 hbx hal het hdeg
        _ _ le_rfl j (child_deg G (Δ - 1) hdeg Finset.univ v j hj)
    obtain ⟨-, s2, -⟩ := step G A hred Δ (Δ - 1) (criticalX Δ) hb hx0 hx1 hbx hal het
      Finset.univ v hch (by rw [hnb]; omega)
    have h := s2 (by rw [hnb]; omega)
    rw [hnb, hv, sc_lam_mul (Δ - 1) (criticalX Δ) hx0 1, pow_one] at h
    exact h
end SPE_CT
open SharpPauliEntanglement.Exact
theorem solution {m : ℕ} (G A : SimpleGraph (Fin m)) (hred : A ≤ G)
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdegree : DegreeBound G Δ) :
    treeActivity Δ = criticalX Δ / (1 + criticalX Δ) ^ (Δ - 1) ∧
    ∀ v : Fin m,
      (degree G v ≤ Δ - 1 →
        connectedSum G A Δ Finset.univ v (treeActivity Δ) ≤ criticalX Δ) ∧
      (degree G v = (Δ - 1) + 1 →
        connectedSum G A Δ Finset.univ v (treeActivity Δ) <
          criticalX Δ * (1 + criticalX Δ)) :=
  SPE_CT.final_generic G A hred Δ hΔ hdegree
