-- Prove2me | solution 1 for DiestelGraphTheory.planar_induce
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:13:46.411117+00:00
-- url     : https://prove2.me/submissions/cd3e3040-422b-4a5f-9d88-c50cd8b755c8

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

open Set DiestelGraphTheory

set_option maxHeartbeats 1000000

private theorem arc_endpoint_order {P : Set (ℝ × ℝ)} {x y a b : ℝ × ℝ}
    (h : IsArcBetween P x y) (h' : IsArcBetween P a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨_, f, hf, hfP, hf0, hf1⟩ := h
  obtain ⟨_, g, hg, hgP, hg0, hg1⟩ := h'
  let F := hf.toHomeomorph.trans (Homeomorph.setCongr hfP)
  let G := hg.toHomeomorph.trans (Homeomorph.setCongr hgP)
  let e := F.trans G.symm
  have he (t : unitInterval) : g (e t) = f t := by
    have ht : G (e t) = F t := G.apply_symm_apply (F t)
    exact congrArg Subtype.val ht
  rcases e.continuous.strictMono_of_inj_boundedOrder' e.injective with hm | hm
  · have h0 : e 0 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 0 ≤ e z := hm.monotone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    have h1 : e 1 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 1 := hm.monotone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    left
    exact ⟨by simpa only [h0, hf0, hg0] using (he 0).symm,
      by simpa only [h1, hf1, hg1] using (he 1).symm⟩
  · have h0 : e 0 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 0 := hm.antitone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    have h1 : e 1 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 1 ≤ e z := hm.antitone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    right
    exact ⟨by simpa only [h0, hf0, hg1] using (he 0).symm,
      by simpa only [h1, hf1, hg0] using (he 1).symm⟩

private theorem arc_ends_eq {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : arcEnds P = {x, y} := by
  ext z
  change (∃ w, IsArcBetween P z w ∨ IsArcBetween P w z) ↔ z ∈ ({x, y} : Set (ℝ × ℝ))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, hw | hw⟩
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inl hxy.1, Or.inr hyx.1]
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inr hxy.2, Or.inl hyx.2]
  · rintro (rfl | rfl)
    exacts [⟨y, Or.inl h⟩, ⟨x, Or.inr h⟩]

private theorem arc_ne {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : x ≠ y := by
  obtain ⟨_, f, hf, _, hx, hy⟩ := h
  intro hxy
  have h01 : (0 : unitInterval) = 1 := hf.injective (hx.trans (hxy.trans hy.symm))
  have h01' := congrArg (fun z : unitInterval => (z : ℝ)) h01
  norm_num at h01'

private theorem arc_reverse {e : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween e x y) : IsArcBetween e y x := by
  obtain ⟨hs, f, hf, hr, h0, h1⟩ := h
  refine ⟨hs, f ∘ unitInterval.symm, hf.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, unitInterval.symm_bijective.surjective.range_eq, Set.image_univ, hr]
  · simpa only [Function.comp_apply, unitInterval.symm_zero] using h1
  · simpa only [Function.comp_apply, unitInterval.symm_one] using h0

theorem solution {V : Type*} (G : SimpleGraph V) (hG : IsPlanar G) (s : Set V) :
    IsPlanar (G.induce s) := by
  obtain ⟨H, ⟨φ⟩⟩ := hG
  let T : Set (ℝ × ℝ) := (fun v : V => (φ v).val) '' s
  have hTH : T ⊆ H.V := by
    rintro _ ⟨a, _, rfl⟩
    exact (φ a).property
  let K : PlaneGraph :=
    { V := T
      E := {e ∈ H.E | arcEnds e ⊆ T}
      V_finite := H.V_finite.subset hTH
      E_finite := H.E_finite.subset (fun _ h => h.1)
      edge_isArc := by
        intro e he
        obtain ⟨a, _, b, _, h⟩ := H.edge_isArc e he.1
        exact ⟨a, he.2 ⟨b, Or.inl h⟩, b, he.2 ⟨a, Or.inr h⟩, h⟩
      ends_injective := fun e he f hf => H.ends_injective e he.1 f hf.1
      interior_disjoint_vertices := fun e he =>
        (H.interior_disjoint_vertices e he.1).mono_right hTH
      interior_disjoint_edges := fun e he f hf => H.interior_disjoint_edges e he.1 f hf.1 }
  let toK (v : s) : K.V := ⟨(φ v.val).val, ⟨v.val, v.property, rfl⟩⟩
  have hInj : Function.Injective toK := by
    intro a b h
    apply Subtype.ext
    apply φ.injective
    exact Subtype.ext (congrArg (fun v : K.V => v.val) h)
  have hSurj : Function.Surjective toK := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  refine ⟨K, ⟨{ toEquiv := Equiv.ofBijective toK ⟨hInj, hSurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro a b
  change K.toSimpleGraph.Adj (toK a) (toK b) ↔ G.Adj a.val b.val
  rw [← φ.map_adj_iff]
  have hneq : (toK a ≠ toK b) ↔ φ a.val ≠ φ b.val := by
    constructor
    · intro h he
      exact h (Subtype.ext (congrArg (fun v : H.V => v.val) he))
    · intro h he
      exact h (Subtype.ext (congrArg (fun v : K.V => v.val) he))
  change (_ ∧ ((∃ e ∈ K.E, IsArcBetween e (φ a.val).val (φ b.val).val) ∨
      ∃ e ∈ K.E, IsArcBetween e (φ b.val).val (φ a.val).val)) ↔
    (_ ∧ ((∃ e ∈ H.E, IsArcBetween e (φ a.val).val (φ b.val).val) ∨
      ∃ e ∈ H.E, IsArcBetween e (φ b.val).val (φ a.val).val))
  rw [hneq]
  have hEnds {e : Set (ℝ × ℝ)} {x y : K.V} (h : IsArcBetween e x.val y.val) :
      arcEnds e ⊆ T := by
    rw [arc_ends_eq h]
    exact Set.insert_subset x.property (Set.singleton_subset_iff.mpr y.property)
  constructor
  · rintro ⟨hne, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
    · exact ⟨hne, Or.inl ⟨e, he.1, h⟩⟩
    · exact ⟨hne, Or.inr ⟨e, he.1, h⟩⟩
  · rintro ⟨hne, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
    · exact ⟨hne, Or.inl ⟨e, ⟨he, hEnds (x := toK a) (y := toK b) h⟩, h⟩⟩
    · exact ⟨hne, Or.inr ⟨e, ⟨he, hEnds (x := toK b) (y := toK a) h⟩, h⟩⟩
