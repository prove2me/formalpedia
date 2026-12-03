-- Prove2me | solution 1 for DiestelGraphTheory.planar_four_neighbor_pairing
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:30:10.979683+00:00
-- url     : https://prove2.me/submissions/eed81153-3b25-4de8-b127-734f6f42de00

import Theorems.hex_ca.hex_6c.Thm_DiestelGraphTheory_plane_path_realization
import Theorems.hex_e0.hex_8e.Thm_DiestelGraphTheory_four_arc_pairing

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

private theorem edge_on_adj (G : PlaneGraph) {x y : G.V} (h : G.toSimpleGraph.Adj x y) :
    ∃ e ∈ G.E, IsArcBetween e x.val y.val := by
  change x ≠ y ∧ ((∃ e ∈ G.E, IsArcBetween e x.val y.val) ∨
    ∃ e ∈ G.E, IsArcBetween e y.val x.val) at h
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, h⟩
  · exact ⟨e, he, arc_reverse h⟩

theorem solution {V : Type*} (G : SimpleGraph V) (hG : IsPlanar G)
    (v : V) (x : Fin 4 ↪ ({v}ᶜ : Set V)) (hAdj : ∀ i, G.Adj v (x i).val) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ (p : (G.induce ({v}ᶜ : Set V)).Walk (x (σ 0)) (x (σ 2)))
        (q : (G.induce ({v}ᶜ : Set V)).Walk (x (σ 1)) (x (σ 3))),
        ∃ w, w ∈ p.support ∧ w ∈ q.support := by
  classical
  obtain ⟨D, ⟨φ⟩⟩ := hG
  let s : Set V := {v}ᶜ
  let H := G.induce s
  let incl : H →g D.toSimpleGraph := φ.toHom.comp (SimpleGraph.Embedding.induce (G := G) s).toHom
  have incl_val (w : s) : incl w = φ w.val := rfl
  have incl_inj : Function.Injective incl := φ.injective.comp Subtype.val_injective
  let o := (φ v).val
  let X (i : Fin 4) := (φ (x i).val).val
  have hXinj : Function.Injective X := Subtype.val_injective.comp
    (φ.injective.comp (Subtype.val_injective.comp x.injective))
  have hXo (i : Fin 4) : X i ≠ o :=
    fun h => (x i).property (φ.injective (Subtype.ext h))
  choose e hE hA using fun i => edge_on_adj D ((SimpleGraph.Iso.map_adj_iff φ).mpr (hAdj i))
  have hArc (i : Fin 4) : IsArcBetween (e i) o (X i) := hA i
  have hEnds (i : Fin 4) : arcEnds (e i) = {o, X i} := arc_ends_eq (hArc i)
  have hoE (i : Fin 4) : o ∈ e i := by
    obtain ⟨_, f, hf, hr, h0, h1⟩ := hArc i
    exact hr ▸ ⟨0, h0⟩
  have hDistinct (i j : Fin 4) (hij : i ≠ j) : e i ≠ e j := by
    intro hh
    have hj := hArc j
    rw [← hh] at hj
    rcases arc_endpoint_order (hArc i) hj with h | h
    · exact hij (hXinj h.2)
    · exact hXo j h.1.symm
  have hMeet (i j : Fin 4) (hij : i ≠ j) : e i ∩ e j ⊆ {o} := by
    rintro z ⟨hzi, hzj⟩
    by_contra hz
    have hxi : z = X i := by
      by_contra h
      have hi : z ∈ arcInterior (e i) := ⟨hzi, by simpa [hEnds i, hz, h]⟩
      exact Set.disjoint_left.mp (D.interior_disjoint_edges _ (hE i) _ (hE j) (hDistinct i j hij)) hi hzj
    have hj : z ∈ arcInterior (e j) := ⟨hzj, by
      rw [hEnds j, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact fun h => h.elim hz (fun he => hij (hXinj (hxi.symm.trans he)))⟩
    exact Set.disjoint_left.mp (D.interior_disjoint_edges _ (hE j) _ (hE i)
      (hDistinct i j hij).symm) hj hzi
  obtain ⟨σ, hPair⟩ := four_arc_pairing o X e hArc hMeet
  refine ⟨σ, ?_⟩
  intro p q
  by_contra hNo
  have realize {u w : s} (p : H.Walk u w) (hne : u ≠ w) :
      ∃ (A : Set (Set (ℝ × ℝ))) (γ : Path (incl u).val (incl w).val),
        A ⊆ D.E ∧ Function.Injective γ ∧ Set.range γ = ⋃₀ A ∧
        (∀ z ∈ Set.range γ, z ∈ D.V → ∃ a ∈ p.support, (incl a).val = z) := by
    let p' : H.Walk u w := p.toPath
    have hp' : p'.IsPath := p.toPath.property
    let p'' := p'.map incl
    have hp'' : p''.IsPath := (SimpleGraph.Walk.isPath_map_iff_of_injective (f := incl) (p := p') incl_inj).mpr hp'
    obtain ⟨A, γ, hAD, hi, hRange, hSource⟩ :=
      plane_path_realization D p'' hp'' (incl_inj.ne hne)
    refine ⟨A, γ, hAD, hi, hRange, ?_⟩
    intro z hz hV
    rw [hRange] at hz
    obtain ⟨a, ha, hEq⟩ := hSource z hV hz
    change a ∈ (p'.map incl).support at ha
    rw [SimpleGraph.Walk.support_map] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, p.support_toPath_subset_support hb, hEq⟩
  obtain ⟨A, P, hA, hP, hPR, hPS⟩ :=
    realize p (x.injective.ne (σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)))
  obtain ⟨B, Q, hB, _, hQR, hQS⟩ :=
    realize q (x.injective.ne (σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)))
  have origin_avoided {u w : s} {γ : Path (incl u).val (incl w).val} {p : H.Walk u w}
      (hs : ∀ z ∈ Set.range γ, z ∈ D.V → ∃ a ∈ p.support, (incl a).val = z) : o ∉ range γ := by
    intro hz
    obtain ⟨a, _, ha⟩ := hs o hz (φ v).property
    exact a.property (φ.injective (Subtype.ext ha))
  have hPo := origin_avoided hPS
  have hQo := origin_avoided hQS
  have no_common_vertex {z : ℝ × ℝ} (hzV : z ∈ D.V) (hzP : z ∈ range P) (hzQ : z ∈ range Q) :
      False := by
    obtain ⟨a, ha, haEq⟩ := hPS z hzP hzV
    obtain ⟨b, hb, hbEq⟩ := hQS z hzQ hzV
    have hab : a = b := incl_inj (Subtype.ext (haEq.trans hbEq.symm))
    exact hNo ⟨b, hab ▸ ha, hb⟩
  have hPQ : Disjoint (Set.range P) (Set.range Q) := by
    apply Set.disjoint_left.mpr
    intro z hzP hzQ
    by_cases hzV : z ∈ D.V
    · exact no_common_vertex hzV hzP hzQ
    · obtain ⟨a, ha, haz⟩ := mem_sUnion.mp (hPR ▸ hzP)
      obtain ⟨b, hb, hbz⟩ := mem_sUnion.mp (hQR ▸ hzQ)
      obtain ⟨u, hu, w, hw, huArc⟩ := D.edge_isArc a (hA ha)
      have haI : z ∈ arcInterior a := by
        refine ⟨haz, ?_⟩
        rw [arc_ends_eq huArc, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact fun h => hzV (h.elim (fun he => he.symm ▸ hu) (fun he => he.symm ▸ hw))
      by_cases hab : a = b
      · obtain ⟨_, f, _, hr, h0, _⟩ := huArc
        have hua : u ∈ a := hr ▸ ⟨0, h0⟩
        exact no_common_vertex hu (hPR.symm ▸ mem_sUnion.mpr ⟨a, ha, hua⟩)
          (hQR.symm ▸ mem_sUnion.mpr ⟨b, hb, hab ▸ hua⟩)
      · exact Set.disjoint_left.mp (D.interior_disjoint_edges a (hA ha) b (hB hb) hab) haI hbz
  have only_leaf {R : Set (ℝ × ℝ)} {F : Set (Set (ℝ × ℝ))} (hR : R = ⋃₀ F)
      (hFD : F ⊆ D.E) (hNoO : o ∉ R) (z : ℝ × ℝ) (hz : z ∈ R) (i : Fin 4) (hi : z ∈ e i) :
      z = X i := by
    by_contra h
    have hI : z ∈ arcInterior (e i) := by
      refine ⟨hi, ?_⟩
      rw [hEnds i, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact fun h' => h'.elim (fun he => hNoO (he ▸ hz)) h
    obtain ⟨f, hf, hfz⟩ := mem_sUnion.mp (hR ▸ hz)
    have hDif : e i ≠ f := by
      intro he
      exact hNoO (hR.symm ▸ mem_sUnion.mpr ⟨f, hf, he ▸ hoE i⟩)
    exact Set.disjoint_left.mp (D.interior_disjoint_edges _ (hE i) _ (hFD hf) hDif) hI hfz
  have all_indices (i : Fin 4) : i = σ 0 ∨ i = σ 1 ∨ i = σ 2 ∨ i = σ 3 := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j <;> simp
  apply hPair P Q hP hPo ?_ ?_ hPQ
  · intro z hz i hi
    have hEq := only_leaf hPR hA hPo z hz i hi
    refine ⟨hEq, ?_⟩
    rcases all_indices i with h | h | h | h
    · exact Or.inl h
    · exact (Set.disjoint_left.mp hPQ hz (hEq.trans (congrArg X h) ▸ Q.source_mem_range)).elim
    · exact Or.inr h
    · exact (Set.disjoint_left.mp hPQ hz (hEq.trans (congrArg X h) ▸ Q.target_mem_range)).elim
  · intro z hz i hi
    have hEq := only_leaf hQR hB hQo z hz i hi
    refine ⟨hEq, ?_⟩
    rcases all_indices i with h | h | h | h
    · exact (Set.disjoint_left.mp hPQ (hEq.trans (congrArg X h) ▸ P.source_mem_range) hz).elim
    · exact Or.inl h
    · exact (Set.disjoint_left.mp hPQ (hEq.trans (congrArg X h) ▸ P.target_mem_range) hz).elim
    · exact Or.inr h
