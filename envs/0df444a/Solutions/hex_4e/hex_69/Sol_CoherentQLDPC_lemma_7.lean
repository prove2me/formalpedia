-- Prove2me | solution 1 for CoherentQLDPC.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:51:52.032237+00:00
-- url     : https://prove2.me/submissions/8bf1d520-bef9-4c1d-b21c-218ab30b37c5

import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

set_option autoImplicit false

open Classical
open scoped ENNReal

namespace CoherentQLDPC

private theorem unionBound {I X : Type} [DecidableEq X] (A : Finset I)
    (S : I → Finset X) (m : ℕ) (h : ∀ i ∈ A, (S i).card ≤ m) :
    (A.biUnion S).card ≤ A.card * m := by
  calc
    (A.biUnion S).card ≤ ∑ i ∈ A, (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ A, m := Finset.sum_le_sum h
    _ = A.card * m := by simp

private theorem checkDegree {n w ℓ : ℕ} (C : StabilizerCode n) (h : C.IsLDPC w ℓ)
    (x : Fin n) : (Finset.univ.filter fun y => C.checkGraph.Adj x y).card ≤ ℓ * (w - 1) := by
  classical
  let J := Finset.univ.filter fun j => x ∈ pauliSupp (C.word j)
  let S := fun j => (pauliSupp (C.word j)).erase x
  have hS : ∀ j ∈ J, (S j).card ≤ w - 1 := by
    intro j hj
    have hx := (Finset.mem_filter.mp hj).2
    change ((pauliSupp (C.word j)).erase x).card ≤ w - 1
    rw [Finset.card_erase_of_mem hx]
    exact Nat.sub_le_sub_right (h.1 j) 1
  have hsub : (Finset.univ.filter fun y => C.checkGraph.Adj x y) ⊆ J.biUnion S := by
    intro y hy
    obtain ⟨hne, hj | hj⟩ := (Finset.mem_filter.mp hy).2
    · obtain ⟨j, hxj, hyj⟩ := hj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩,
        Finset.mem_erase.mpr ⟨hne.symm, hyj⟩⟩
    · obtain ⟨j, hyj, hxj⟩ := hj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩,
        Finset.mem_erase.mpr ⟨hne.symm, hyj⟩⟩
  exact (Finset.card_le_card hsub).trans ((unionBound J S _ hS).trans
    (Nat.mul_le_mul_right _ (h.2 x)))

-- Choose one witness qubit per location. The layer and witness together identify the location.
private theorem locationBound {n D r : ℕ} (c : Circuit n D r)
    (A : Finset (Loc c.size)) (U : Finset (Fin n))
    (hit : ∀ α ∈ A, ∃ x ∈ U, x ∈ c.supp α) : A.card ≤ D * U.card := by
  classical
  let point (α : ↥A) : Fin n := (hit α α.property).choose
  have hpoint (α : ↥A) : point α ∈ U ∧ point α ∈ c.supp α := (hit α α.property).choose_spec
  let f (α : ↥A) : Fin D × ↥U := (α.val.1, ⟨point α, (hpoint α).1⟩)
  have hf : Function.Injective f := by
    intro ⟨⟨t, a⟩, ha⟩ ⟨⟨s, b⟩, hb⟩ heq
    have hts : t = s := congrArg Prod.fst heq
    subst s
    have hp : point ⟨⟨t, a⟩, ha⟩ = point ⟨⟨t, b⟩, hb⟩ :=
      congrArg (fun p : Fin D × ↥U => p.2.val) heq
    have hab : a = b := by
      by_contra hne
      exact Finset.disjoint_left.mp (c.supp_disjoint t a b hne)
        (hpoint ⟨⟨t, a⟩, ha⟩).2 (hp.symm ▸ (hpoint ⟨⟨t, b⟩, hb⟩).2)
    subst b
    rfl
  simpa using Fintype.card_le_of_injective f hf

private theorem interactionAdj {n D r : ℕ} (c : Circuit n D r) (G : SimpleGraph (Fin n))
    (α β : Loc c.size) : (c.interactionGraph G).Adj α β ↔
      α ≠ β ∧ ∃ x ∈ c.supp α, ∃ y ∈ c.supp β, x = y ∨ G.Adj x y := by
  rw [Circuit.interactionGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨y, hy, x, hx, hxy⟩ := h
      exact ⟨hne, x, hx, y, hy, hxy.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

private theorem interactionDegree {n D r w ℓ : ℕ} (C : StabilizerCode n) (h : C.IsLDPC w ℓ)
    (c : Circuit n D r) (α : Loc c.size) :
    (Finset.univ.filter fun β => (c.interactionGraph C.checkGraph).Adj α β).card ≤
      D * (ℓ * (w - 1) + 1) * r - 1 := by
  classical
  let N (x : Fin n) := insert x (Finset.univ.filter fun y => C.checkGraph.Adj x y)
  let U := (c.supp α).biUnion N
  let A := Finset.univ.filter fun β => α = β ∨ (c.interactionGraph C.checkGraph).Adj α β
  have hU : U.card ≤ r * (ℓ * (w - 1) + 1) := by
    apply (unionBound (c.supp α) N _ ?_).trans (Nat.mul_le_mul_right _ (c.supp_card α))
    intro x _
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (checkDegree C h x) 1)
  have hA : A.card ≤ D * (ℓ * (w - 1) + 1) * r := by
    calc
      A.card ≤ D * U.card := by
        apply locationBound c A U
        intro β hβ
        rcases (Finset.mem_filter.mp hβ).2 with he | he
        · subst β
          obtain ⟨x, hx⟩ := c.supp_nonempty α
          exact ⟨x, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_insert_self _ _⟩, hx⟩
        · obtain ⟨_, x, hx, y, hy, hxy⟩ := (interactionAdj c C.checkGraph α β).mp he
          refine ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, hy⟩
          exact Finset.mem_insert.mpr (hxy.elim (fun e => Or.inl e.symm)
            (fun e => Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)))
      _ ≤ D * (r * (ℓ * (w - 1) + 1)) := Nat.mul_le_mul_left _ hU
      _ = _ := by ac_rfl
  have hErase : (Finset.univ.filter fun β => (c.interactionGraph C.checkGraph).Adj α β) = A.erase α := by
    ext β
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro he
      exact ⟨he.ne.symm, Or.inr he⟩
    · rintro ⟨hne, he | he⟩
      · exact (hne he.symm).elim
      · exact he
  have hα : α ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  rw [hErase, Finset.card_erase_of_mem hα]
  exact Nat.sub_le_sub_right hA 1

private theorem supportBound {n D r : ℕ} (c : Circuit n D r) (K : Finset (Loc c.size)) :
    (c.suppSet K).card ≤ r * K.card := by
  simpa [Circuit.suppSet, Nat.mul_comm] using unionBound K c.supp r (fun α _ => c.supp_card α)

private theorem supportComponent {n D r : ℕ} (c : Circuit n D r) (G : SimpleGraph (Fin n))
    (B : Finset (Loc c.size)) (T : Finset (Fin n)) (hT : IsComponentOf G (c.suppSet B) T) :
    ∃ K, IsComponentOf (c.interactionGraph G) B K ∧ T ⊆ c.suppSet K := by
  classical
  let H := c.interactionGraph G
  let HB := H.induce (B : Set (Loc c.size))
  let GT := G.induce (T : Set (Fin n))
  have hcover (x : ↥T) : ∃ a ∈ B, x.val ∈ c.supp a := Finset.mem_biUnion.mp (hT.1 x.property)
  let f (x : ↥T) : ↥B := ⟨(hcover x).choose, (hcover x).choose_spec.1⟩
  have hf (x : ↥T) : x.val ∈ c.supp (f x).val := (hcover x).choose_spec.2
  -- An edge of the qubit graph becomes an edge or a repeated location.
  have hstep {x y : ↥T} (e : GT.Adj x y) : HB.Reachable (f x) (f y) := by
    by_cases hxy : (f x).val = (f y).val
    · rw [Subtype.ext hxy]
    · apply SimpleGraph.Adj.reachable
      exact (interactionAdj c G _ _).mpr ⟨hxy, x, hf x, y, hf y, Or.inr e⟩
  have hmap {x y : ↥T} (hxy : GT.Reachable x y) : HB.Reachable (f x) (f y) := by
    have chain := (GT.reachable_iff_reflTransGen x y).mp hxy
    clear hxy
    induction chain with
    | refl => rfl
    | tail _ e ih => exact ih.trans (hstep e)
  obtain ⟨x₀⟩ := hT.2.1.nonempty
  let Q := HB.connectedComponentMk (f x₀)
  let K := B.filter fun a => ∃ ha : a ∈ B, (⟨a, ha⟩ : ↥B) ∈ Q.supp
  have hK {a : ↥B} : a.val ∈ K ↔ a ∈ Q.supp := by
    simp [K, a.property]
  have hKB : K ⊆ B := Finset.filter_subset _ _
  have hconn : IsConnectedSet H K := by
    let g : Q.toSimpleGraph →g H.induce (K : Set (Loc c.size)) :=
      { toFun := fun a => ⟨a.val.val, hK.mpr a.property⟩
        map_rel' := fun e => e }
    apply Q.connected_toSimpleGraph.map g
    intro a
    let b : ↥B := ⟨a.val, hKB a.property⟩
    exact ⟨⟨b, hK.mp a.property⟩, Subtype.ext rfl⟩
  refine ⟨K, ⟨hKB, hconn, ?_⟩, ?_⟩
  · intro a ha b hb hn e
    have haQ : (⟨a, hKB ha⟩ : ↥B) ∈ Q.supp := hK.mp ha
    have eB : HB.Adj ⟨a, hKB ha⟩ ⟨b, hb⟩ := e
    exact hn (hK.mpr (Q.mem_supp_of_adj_mem_supp haQ eB))
  · intro x hx
    let a : ↥T := ⟨x, hx⟩
    have hreach := hmap (hT.2.1.preconnected a x₀)
    have hmem : f a ∈ Q.supp := (Q.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.eq.mpr hreach)
    exact Finset.mem_biUnion.mpr ⟨(f a).val, hK.mpr hmem, hf a⟩

end CoherentQLDPC

open CoherentQLDPC

theorem solution {n D r w ℓ : ℕ} (C : StabilizerCode n) (hLDPC : C.IsLDPC w ℓ)
    (c : Circuit n D r) :
    Fintype.card (Loc c.size) ≤ D * n ∧
      (∀ α : Loc c.size,
        (Finset.univ.filter fun β => (c.interactionGraph C.checkGraph).Adj α β).card ≤
          D * (ℓ * (w - 1) + 1) * r - 1) ∧
      (∀ K : Finset (Loc c.size), IsConnectedSet (c.interactionGraph C.checkGraph) K →
        (c.suppSet K).card ≤ r * K.card) ∧
      (∀ (B : Finset (Loc c.size)) (T : Finset (Fin n)),
        IsComponentOf C.checkGraph (c.suppSet B) T →
          ∃ K, IsComponentOf (c.interactionGraph C.checkGraph) B K ∧ T ⊆ c.suppSet K ∧
            T.card ≤ (c.suppSet K).card ∧ (c.suppSet K).card ≤ r * K.card) := by
  classical
  refine ⟨?_, interactionDegree C hLDPC c, fun K _ => supportBound c K, ?_⟩
  · simpa using locationBound c Finset.univ Finset.univ (fun a _ => by
      obtain ⟨x, hx⟩ := c.supp_nonempty a
      exact ⟨x, Finset.mem_univ _, hx⟩)
  · intro B T hT
    obtain ⟨K, hK, hsub⟩ := supportComponent c C.checkGraph B T hT
    exact ⟨K, hK, hsub, Finset.card_le_card hsub, supportBound c K⟩
