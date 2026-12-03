-- Prove2me | solution 1 for DiestelGraphTheory.plane_tree_complement_preconnected
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:48:19.191154+00:00
-- url     : https://prove2.me/submissions/d872dce7-452e-487b-b868-ef49d460cfbb

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph
import Theorems.hex_d7.hex_e2.Thm_janiszewski_compact_preconnected_intersection
import Theorems.hex_b2.hex_17.Thm_JordanCurve_simple_arc_complement_connected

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

private theorem drawing_compact (G : PlaneGraph) : IsCompact G.pointSet := by
  refine G.V_finite.isCompact.union (G.E_finite.isCompact_sUnion ?_)
  intro e he
  obtain ⟨x, _, y, _, _, f, hf, hr, _, _⟩ := G.edge_isArc e he
  rw [← hr]
  exact isCompact_range hf.continuous

private theorem pendant_union_complement {K e : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (hK : IsCompact K) (hc : IsPreconnected Kᶜ) (hArc : IsArcBetween e x y)
    (hMeet : K ∩ e = {y}) : IsPreconnected (K ∪ e)ᶜ := by
  obtain ⟨_, f, hf, hr, _, _⟩ := hArc
  have he : IsCompact e := hr ▸ isCompact_range hf.continuous
  let p : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph
  have hRange : Set.range (p.symm ∘ f) = p ⁻¹' e := by
    rw [Set.range_comp, hr, p.image_symm]
  have hArcComp : IsPreconnected eᶜ := by
    apply p.isPreconnected_preimage.mp
    change IsPreconnected (p ⁻¹' e)ᶜ
    rw [← hRange]
    exact (JordanCurve.simple_arc_complement_connected (p.symm ∘ f)
      (p.symm.continuous.comp hf.continuous) (p.symm.injective.comp hf.injective)).isPreconnected
  let F := Complex.equivRealProdCLM.toHomeomorph
  let S := F ⁻¹' K
  let T := F ⁻¹' e
  apply F.isPreconnected_preimage.mp
  change IsPreconnected (S ∪ T)ᶜ
  by_cases hne : ((S ∪ T)ᶜ).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hS : IsPreconnected Sᶜ := F.isPreconnected_preimage.mpr hc
    have hT : IsPreconnected Tᶜ := F.isPreconnected_preimage.mpr hArcComp
    have hST : IsPreconnected (S ∩ T) := by
      change IsPreconnected (F ⁻¹' (K ∩ e))
      rw [hMeet]
      exact F.isPreconnected_preimage.mpr isPreconnected_singleton
    have heq : connectedComponentIn (S ∪ T)ᶜ a = (S ∪ T)ᶜ :=
      (connectedComponentIn_subset _ _).antisymm fun b hb => by
        have haS : a ∈ Sᶜ := fun h => ha (Or.inl h)
        have haT : a ∈ Tᶜ := fun h => ha (Or.inr h)
        exact janiszewski_compact_preconnected_intersection S T a b
          (F.isCompact_preimage.mpr hK) (F.isCompact_preimage.mpr he) hST ha hb
          (by rw [hS.connectedComponentIn haS]; exact fun h => hb (Or.inl h))
          (by rw [hT.connectedComponentIn haT]; exact fun h => hb (Or.inr h))
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

private theorem remove_pendant (G : PlaneGraph) (hG : G.toSimpleGraph.IsTree)
    [Nontrivial G.V] :
    ∃ (H : PlaneGraph) (e : Set (ℝ × ℝ)) (x y : ℝ × ℝ),
      H.toSimpleGraph.IsTree ∧ Nat.card H.V < Nat.card G.V ∧ IsArcBetween e x y ∧
      H.pointSet ∩ e = {y} ∧ G.pointSet = H.pointSet ∪ e := by
  classical
  letI : Fintype G.V := G.V_finite.fintype
  obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hvw, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hvwne : v ≠ w := hvw.ne
  have hvwval : v.val ≠ w.val := fun h => hvwne (Subtype.ext h)
  have adjacent := hvw
  change v ≠ w ∧ ((∃ e ∈ G.E, IsArcBetween e v.val w.val) ∨
    ∃ e ∈ G.E, IsArcBetween e w.val v.val) at adjacent
  obtain ⟨e, he, hArc⟩ : ∃ e ∈ G.E, IsArcBetween e v.val w.val := by
    rcases adjacent.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · exact ⟨e, he, h⟩
    · exact ⟨e, he, arc_reverse h⟩
  have avoids (f : Set (ℝ × ℝ)) (hf : f ∈ G.E) (hne : f ≠ e)
      (a b : G.V) (h : IsArcBetween f a.val b.val) : a ≠ v := by
    rintro rfl
    have hab : G.toSimpleGraph.Adj a b :=
      ⟨fun heq => arc_ne h (congrArg Subtype.val heq), Or.inl ⟨f, hf, h⟩⟩
    have hb := hw b hab
    apply hne
    apply G.ends_injective f hf e he
    rw [arc_ends_eq h, arc_ends_eq hArc, hb]
  let H : PlaneGraph :=
    { V := G.V \ {v.val}
      E := G.E \ {e}
      V_finite := G.V_finite.subset sdiff_subset
      E_finite := G.E_finite.subset sdiff_subset
      edge_isArc := by
        intro f hf
        obtain ⟨a, ha, b, hb, hab⟩ := G.edge_isArc f hf.1
        have ha' : a ≠ v.val := fun h => avoids f hf.1 hf.2 ⟨a, ha⟩ ⟨b, hb⟩ hab (Subtype.ext h)
        have hb' : b ≠ v.val := fun h => avoids f hf.1 hf.2 ⟨b, hb⟩ ⟨a, ha⟩ (arc_reverse hab) (Subtype.ext h)
        exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩
      ends_injective := fun f hf g hg h => G.ends_injective f hf.1 g hg.1 h
      interior_disjoint_vertices := fun f hf =>
        (G.interior_disjoint_vertices f hf.1).mono_right sdiff_subset
      interior_disjoint_edges := fun f hf g hg h => G.interior_disjoint_edges f hf.1 g hg.1 h }
  have hwH : w.val ∈ H.V := ⟨w.property, Ne.symm hvwval⟩
  have hvH : v.val ∉ H.V := fun h => h.2 rfl
  have hTree : H.toSimpleGraph.IsTree := by
    let equiv : H.V ≃ ({v}ᶜ : Set G.V) :=
      { toFun := fun a => ⟨⟨a.val, a.property.1⟩, fun heq => a.property.2 (congrArg Subtype.val heq)⟩
        invFun := fun a => ⟨a.val.val, ⟨a.val.property, fun heq => a.property (Subtype.ext heq)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let iso : H.toSimpleGraph ≃g (G.toSimpleGraph.induce ({v}ᶜ : Set G.V)) :=
      { toEquiv := equiv
        map_rel_iff' := by
          intro a b
          have hne :
              ((equiv a).val ≠ (equiv b).val) ↔ a ≠ b := by
            constructor
            · intro h heq
              exact h (congrArg (fun z => (equiv z).val) heq)
            · intro h heq
              exact h (Subtype.ext (congrArg (fun z : G.V => z.val) heq))
          have not_removed (u z : H.V) (h : IsArcBetween e u.val z.val) : False := by
            rcases arc_endpoint_order h hArc with h' | h'
            · exact hvH (h'.1 ▸ u.property)
            · exact hvH (h'.2 ▸ z.property)
          change (((equiv a).val ≠ (equiv b).val) ∧
              ((∃ f ∈ G.E, IsArcBetween f a.val b.val) ∨
              ∃ f ∈ G.E, IsArcBetween f b.val a.val)) ↔
            (a ≠ b ∧ ((∃ f ∈ H.E, IsArcBetween f a.val b.val) ∨
              ∃ f ∈ H.E, IsArcBetween f b.val a.val))
          rw [hne]
          constructor
          · rintro ⟨hab, ⟨f, hf, harc⟩ | ⟨f, hf, harc⟩⟩
            · exact ⟨hab, Or.inl ⟨f, ⟨hf, fun h => not_removed a b (h ▸ harc)⟩, harc⟩⟩
            · exact ⟨hab, Or.inr ⟨f, ⟨hf, fun h => not_removed b a (h ▸ harc)⟩, harc⟩⟩
          · rintro ⟨hab, ⟨f, hf, harc⟩ | ⟨f, hf, harc⟩⟩
            · exact ⟨hab, Or.inl ⟨f, hf.1, harc⟩⟩
            · exact ⟨hab, Or.inr ⟨f, hf.1, harc⟩⟩ }
    exact ⟨iso.connected_iff.mpr (hG.connected.induce_compl_singleton_of_degree_eq_one hv),
      iso.isAcyclic_iff.mpr (hG.isAcyclic.induce _)⟩
  obtain ⟨f, _, hr, h0, h1⟩ := hArc.2
  have hve : v.val ∈ e := hr ▸ ⟨0, h0⟩
  have hwe : w.val ∈ e := hr ▸ ⟨1, h1⟩
  refine ⟨H, e, v.val, w.val, hTree,
    Set.ncard_sdiff_singleton_lt_of_mem v.property G.V_finite, hArc, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hze⟩
      have hEnd : z ∈ arcEnds e := by
        by_contra hs
        have hi : z ∈ arcInterior e := ⟨hze, hs⟩
        rcases hz with hz | hz
        · exact Set.disjoint_left.mp (G.interior_disjoint_vertices e he) hi hz.1
        · obtain ⟨g, hg, hzg⟩ := Set.mem_sUnion.mp hz
          exact Set.disjoint_left.mp (G.interior_disjoint_edges e he g hg.1 (Ne.symm hg.2)) hi hzg
      rw [arc_ends_eq hArc] at hEnd
      rcases Set.mem_insert_iff.mp hEnd with rfl | h
      · rcases hz with hz | hz
        · exact (hvH hz).elim
        · obtain ⟨g, hg, hzg⟩ := Set.mem_sUnion.mp hz
          have hi : v.val ∈ arcInterior g := by
            refine ⟨hzg, ?_⟩
            obtain ⟨a, ha, b, hb, hab⟩ := H.edge_isArc g hg
            rw [arc_ends_eq hab]
            rintro (h | h)
            · exact hvH (h ▸ ha)
            · exact hvH ((Set.mem_singleton_iff.mp h) ▸ hb)
          exact (Set.disjoint_left.mp (G.interior_disjoint_vertices g hg.1) hi v.property).elim
      · exact h
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨Or.inl hwH, hwe⟩
  · ext z
    change (z ∈ G.V ∨ z ∈ ⋃₀ G.E) ↔ (z ∈ H.V ∨ z ∈ ⋃₀ H.E) ∨ z ∈ e
    constructor
    · rintro (hz | hz)
      · by_cases h : z = v.val
        · exact Or.inr (h.symm ▸ hve)
        · exact Or.inl (Or.inl ⟨hz, h⟩)
      · obtain ⟨g, hg, hzg⟩ := Set.mem_sUnion.mp hz
        by_cases h : g = e
        · exact Or.inr (h ▸ hzg)
        · exact Or.inl (Or.inr (Set.mem_sUnion.mpr ⟨g, ⟨hg, h⟩, hzg⟩))
    · rintro ((hz | hz) | hz)
      · exact Or.inl hz.1
      · obtain ⟨g, hg, hzg⟩ := Set.mem_sUnion.mp hz
        exact Or.inr (Set.mem_sUnion.mpr ⟨g, hg.1, hzg⟩)
      · exact Or.inr (Set.mem_sUnion.mpr ⟨e, he, hz⟩)

theorem solution (G : PlaneGraph) (hG : G.toSimpleGraph.IsTree) : IsPreconnected G.pointSetᶜ := by
  classical
  suffices main : ∀ n (H : PlaneGraph), Nat.card H.V = n → H.toSimpleGraph.IsTree →
      IsPreconnected H.pointSetᶜ from main (Nat.card G.V) G rfl hG
  intro n
  refine Nat.strongRecOn n ?_
  intro m ih H hm hH
  by_cases hn : Nontrivial H.V
  · letI := hn
    obtain ⟨K, e, x, y, hK, hlt, hArc, hi, hUnion⟩ := remove_pendant H hH
    rw [hm] at hlt
    rw [hUnion]
    exact pendant_union_complement (drawing_compact K) (ih _ hlt K rfl hK) hArc hi
  · letI : Subsingleton H.V := not_nontrivial_iff_subsingleton.mp hn
    obtain ⟨v⟩ := hH.connected.nonempty
    have hV : H.V = {v.val} := by
      ext z
      exact ⟨fun hz => congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : H.V) v),
        fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ v.property⟩
    have hE : H.E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨a, ha, b, hb, h⟩ := H.edge_isArc e he
      exact arc_ne h (congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : H.V) ⟨b, hb⟩))
    have hPoint : H.pointSet = {v.val} := by simp [PlaneGraph.pointSet, hV, hE]
    rw [hPoint]
    let F := Complex.equivRealProdCLM.toHomeomorph
    apply F.isPreconnected_preimage.mp
    have ht : F ⁻¹' ({v.val} : Set (ℝ × ℝ)) = {F.symm v.val} := by
      ext z
      change F z = v.val ↔ z = F.symm v.val
      constructor
      · intro hz
        exact F.injective (hz.trans (F.apply_symm_apply _).symm)
      · intro hz
        rw [hz, F.apply_symm_apply]
    change IsPreconnected (F ⁻¹' ({v.val} : Set (ℝ × ℝ)))ᶜ
    rw [ht]
    exact (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (F.symm v.val)).isPreconnected
