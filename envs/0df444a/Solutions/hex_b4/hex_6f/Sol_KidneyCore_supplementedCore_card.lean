-- Prove2me | solution 1 for KidneyCore.supplementedCore_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:54.431579+00:00
-- url     : https://prove2.me/submissions/974fc55c-0377-4abf-8c07-9c992351d64e

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation
set_option linter.unusedVariables false

open KidneyCore Classical


namespace KidneyCoreAux

variable {Org V : Type*}

/-- The augmented graph in which donor `a` gives exactly to `inl (e a)`. -/
def donorGraph (E : Economy Org V) {k : ℕ} (e : Fin k → V) : CompatibilityGraph (V ⊕ Fin k) where
  edge x y := match y with
    | Sum.inr a => x ≠ Sum.inr a
    | Sum.inl v => match x with
      | Sum.inl u => E.graph.edge u v
      | Sum.inr a => v = e a
  cycleBound := E.graph.cycleBound
  cycleBound_ge_two := E.graph.cycleBound_ge_two

def donorAug (E : Economy Org V) {k : ℕ} (e : Fin k → V) : Augmentation (D := Fin k) E where
  graph := donorGraph E e
  same_bound := rfl
  extends_original := fun u v => Iff.rfl
  dummy_target := fun x d h => h

/-- Lift a cycle of `E.graph` into any augmentation. -/
def liftCycle {D : Type*} {E : Economy Org V} (A : Augmentation (D := D) E)
    (c : DirectedCycle E.graph) : DirectedCycle A.graph where
  length := c.length
  length_ge_two := c.length_ge_two
  length_le_bound := by rw [A.same_bound]; exact c.length_le_bound
  vertex := fun i => Sum.inl (c.vertex i)
  vertex_injective := fun i j h => c.vertex_injective (Sum.inl_injective h)
  compatible := fun i => (A.extends_original _ _).2 (c.compatible i)

theorem liftCycle_covers_inl {D : Type*} {E : Economy Org V} (A : Augmentation (D := D) E)
    (c : DirectedCycle E.graph) (v : V) : (liftCycle A c).Covers (Sum.inl v) ↔ c.Covers v := by
  simp [liftCycle, DirectedCycle.Covers]

theorem liftCycle_not_covers_inr {D : Type*} {E : Economy Org V} (A : Augmentation (D := D) E)
    (c : DirectedCycle E.graph) (a : D) : ¬ (liftCycle A c).Covers (Sum.inr a) := by
  simp [liftCycle, DirectedCycle.Covers]

/-- The two-cycle formed by donor `a` and the vertex `e a`. -/
def donorCycle (E : Economy Org V) {k : ℕ} (e : Fin k → V) (a : Fin k) :
    DirectedCycle (donorAug E e).graph where
  length := 2
  length_ge_two := le_rfl
  length_le_bound := E.graph.cycleBound_ge_two
  vertex := ![Sum.inl (e a), Sum.inr a]
  vertex_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  compatible := by
    intro i
    fin_cases i
    · show (donorGraph E e).edge _ _
      simp [donorGraph, cyclicSucc]
    · show (donorGraph E e).edge _ _
      simp [donorGraph, cyclicSucc]

theorem donorCycle_covers (E : Economy Org V) {k : ℕ} (e : Fin k → V) (a : Fin k)
    (x : V ⊕ Fin k) : (donorCycle E e a).Covers x ↔ x = Sum.inl (e a) ∨ x = Sum.inr a := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [donorCycle]
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), by simp [donorCycle]⟩
    · exact ⟨(1 : Fin 2), by simp [donorCycle]⟩

/-- Lift an exchange and add the donor two-cycles. Requires the donor targets to be distinct
and uncovered by `X`. -/
def donorExchange (E : Economy Org V) {k : ℕ} (e : Fin k → V) (he : Function.Injective e)
    (X : Exchange E.graph) (hX : ∀ a, ¬ X.Covers (e a)) : Exchange (donorAug E e).graph where
  cycles := X.cycles.map (liftCycle (donorAug E e)) ++ (List.finRange k).map (donorCycle E e)
  vertex_disjoint := by
    intro c₁ h₁ c₂ h₂ hne x hx
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at h₁ h₂
    rcases h₁ with ⟨d₁, hd₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases h₂ with ⟨d₂, hd₂, rfl⟩ | ⟨a₂, rfl⟩
    · have hne' : d₁ ≠ d₂ := fun h => hne (h ▸ rfl)
      rcases x with v | b
      · exact X.vertex_disjoint d₁ hd₁ d₂ hd₂ hne' v
          ⟨(liftCycle_covers_inl _ _ _).1 hx.1, (liftCycle_covers_inl _ _ _).1 hx.2⟩
      · exact liftCycle_not_covers_inr _ _ _ hx.1
    · rcases x with v | b
      · have h2 := (donorCycle_covers E e a₂ _).1 hx.2
        simp at h2; subst h2
        exact hX a₂ ⟨d₁, hd₁, (liftCycle_covers_inl _ _ _).1 hx.1⟩
      · exact liftCycle_not_covers_inr _ _ _ hx.1
    · rcases x with v | b
      · have h1 := (donorCycle_covers E e a₁ _).1 hx.1
        simp at h1; subst h1
        exact hX a₁ ⟨d₂, hd₂, (liftCycle_covers_inl _ _ _).1 hx.2⟩
      · exact liftCycle_not_covers_inr _ _ _ hx.2
    · have hne' : a₁ ≠ a₂ := fun h => hne (h ▸ rfl)
      have h1 := (donorCycle_covers E e a₁ _).1 hx.1
      have h2 := (donorCycle_covers E e a₂ _).1 hx.2
      rcases x with v | b
      · simp at h1 h2; subst h1; exact hne' (he h2)
      · simp at h1 h2; subst h1; exact hne' h2

theorem donorExchange_covers_inl (E : Economy Org V) {k : ℕ} (e : Fin k → V)
    (he : Function.Injective e) (X : Exchange E.graph) (hX : ∀ a, ¬ X.Covers (e a)) (v : V) :
    (donorExchange E e he X hX).Covers (Sum.inl v) ↔ X.Covers v ∨ ∃ a, e a = v := by
  constructor
  · rintro ⟨c, hc, hcv⟩
    simp only [donorExchange, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨d, hd, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨d, hd, (liftCycle_covers_inl _ _ _).1 hcv⟩
    · have := (donorCycle_covers E e a _).1 hcv
      simp at this
      exact Or.inr ⟨a, this.symm⟩
  · rintro (⟨d, hd, hdv⟩ | ⟨a, rfl⟩)
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hd),
        (liftCycle_covers_inl _ _ _).2 hdv⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange a)),
        (donorCycle_covers E e a _).2 (Or.inl rfl)⟩

end KidneyCoreAux

open KidneyCoreAux

/-- Supplementation: an exchange whose positive deficit against target `b` is at most `d`
can be completed to meet the target using at most `d` designer donors. -/
theorem supplement_of_deficit {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (b : Org → ℕ) (hb : ∀ i, b i ≤ organizationPatientCount E i)
    (X : Exchange E.graph) (d : ℕ) (hX : aggregateDeficit E b X ≤ d) :
    ∃ k, k ≤ d ∧ ∃ A : Augmentation (D := Fin k) E, ∃ X' : Exchange A.graph,
      ∀ i, b i ≤ augmentedUtility E A X' i := by
  classical
  -- uncovered patients of organization i
  let Unc : Org → Finset V := fun i =>
    Finset.univ.filter fun v => E.owner v = i ∧ E.utilityBearing v ∧ ¬ X.Covers v
  let Cov : Org → Finset V := fun i =>
    Finset.univ.filter fun v => E.owner v = i ∧ E.utilityBearing v ∧ X.Covers v
  have hutil : ∀ i, organizationUtility E X i = (Cov i).card := by
    intro i
    simp only [organizationUtility, Cov]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcount : ∀ i, organizationPatientCount E i = (Cov i).card + (Unc i).card := by
    intro i
    simp only [organizationPatientCount]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Cov, Unc]
      tauto
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cov, Unc] at h1 h2
      exact h2.2.2 h1.2.2
  have hdef : ∀ i, positiveDeficit (b i) (organizationUtility E X i) ≤ (Unc i).card := by
    intro i
    have := hb i
    rw [hcount i, ← hutil i] at this
    unfold positiveDeficit
    split_ifs <;> omega
  choose T hTsub hTcard using fun i => Finset.exists_subset_card_eq (hdef i)
  let S : Finset V := Finset.univ.biUnion T
  have hdisj : (Set.univ : Set Org).PairwiseDisjoint T := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    have h1 := hTsub i hvi
    have h2 := hTsub j hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Unc] at h1 h2
    exact hij (h1.1.symm.trans h2.1)
  have hScard : S.card = aggregateDeficit E b X := by
    simp only [S, aggregateDeficit]
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
    exact Finset.sum_congr rfl fun i _ => hTcard i
  let k := S.card
  let eq : Fin k ≃ S := S.equivFin.symm
  let e : Fin k → V := fun a => (eq a).1
  have he : Function.Injective e := fun a b h => eq.injective (Subtype.ext h)
  have hSunc : ∀ v ∈ S, ¬ X.Covers v := by
    intro v hv
    obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.1 hv
    have := hTsub i hvi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Unc] at this
    exact this.2.2
  have hXe : ∀ a, ¬ X.Covers (e a) := fun a => hSunc _ (eq a).2
  refine ⟨k, (show S.card ≤ d by rw [hScard]; exact hX), donorAug E e, donorExchange E e he X hXe, fun i => ?_⟩
  have hrange : ∀ v ∈ S, ∃ a, e a = v := fun v hv => ⟨eq.symm ⟨v, hv⟩, by simp [e]⟩
  calc b i ≤ organizationUtility E X i + positiveDeficit (b i) (organizationUtility E X i) := by
        unfold positiveDeficit; split_ifs <;> omega
    _ = (Cov i ∪ T i).card := by
        rw [← hTcard i, hutil i, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro v h1 h2
        have := hTsub i h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cov, Unc] at h1 this
        exact this.2.2 h1.2.2
    _ ≤ augmentedUtility E (donorAug E e) (donorExchange E e he X hXe) i := by
        unfold augmentedUtility
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Cov] at hv ⊢
        rcases hv with h | h
        · exact ⟨h.1, h.2.1, (donorExchange_covers_inl E e he X hXe v).2 (Or.inl h.2.2)⟩
        · have := hTsub i h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Unc] at this
          refine ⟨this.1, this.2.1, (donorExchange_covers_inl E e he X hXe v).2 (Or.inr ?_)⟩
          exact hrange v (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) : HasSupplementedCoreAtMost E (Nat.card V) := by
  have hX0 : ∀ c ∈ ([] : List (DirectedCycle E.graph)), ∀ c' ∈ ([] : List (DirectedCycle E.graph)),
      c ≠ c' → ∀ v, ¬ (c.Covers v ∧ c'.Covers v) := by simp
  let X0 : Exchange E.graph := ⟨[], hX0⟩
  have hdef : aggregateDeficit E (organizationPatientCount E) X0 ≤ Nat.card V := by
    have h0 : ∀ i, organizationUtility E X0 i = 0 := by
      intro i
      simp only [organizationUtility]
      rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨v, -, -, c, hc, -⟩
      simp [X0] at hc
    unfold aggregateDeficit
    simp only [h0, positiveDeficit, Nat.zero_le, if_true, Nat.sub_zero]
    -- sum of patient counts ≤ |V|
    have : ∀ i, organizationPatientCount E i =
        (Finset.univ.filter fun v => E.owner v = i ∧ E.utilityBearing v).card := by
      intro i
      simp only [organizationPatientCount]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [this]
    rw [← Finset.card_biUnion]
    · rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (h1.1.symm.trans h2.1)
  obtain ⟨k, hk, A, X', hX'⟩ := supplement_of_deficit E (organizationPatientCount E)
    (fun i => le_rfl) X0 _ hdef
  refine ⟨k, hk, A, X', ?_⟩
  rintro ⟨S, hS, Y, -, hlt⟩
  obtain ⟨i, hi⟩ := hS
  have h1 := hlt i hi
  have h2 := hX' i
  have h3 : organizationUtility E Y i ≤ organizationPatientCount E i := by
    unfold organizationUtility organizationPatientCount
    exact Nat.card_mono (Set.toFinite _) fun v hv => ⟨hv.1, hv.2.1⟩
  omega
