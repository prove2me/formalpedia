-- Prove2me | solution 1 for WalkingCat.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:13:50.407394+00:00
-- url     : https://prove2.me/submissions/0504eb9d-3a0f-432f-9839-95161cabc6bd

import Mathlib
import Definitions.hex_98.hex_e2.Def_WalkingCat_TannerThickness
import Theorems.hex_34.hex_f9.Thm_AlonTarsi_card_le_two_mul_card_verts
import Theorems.hex_a0.hex_a4.Thm_AlonTarsi_cycleCount_le_card_nonisolated
import Theorems.hex_93.hex_c7.Thm_AlonTarsi_four_le_card_face_of_two_le
import Theorems.hex_ff.hex_71.Thm_LeanPool_K5MinorFreeChoosability_PlaneMap_euler
import Theorems.hex_60.hex_68.Thm_LeanPool_K5MinorFreeChoosability_card_dart_eq_two_mul
import Theorems.hex_61.hex_e7.Thm_LeanPool_K5MinorFreeChoosability_card_edgeSet_eq_cycleCount
import Theorems.hex_2f.hex_96.Thm_LeanPool_K5MinorFreeChoosability_cycleCount_one
import Theorems.hex_f0.hex_fd.Thm_LeanPool_K5MinorFreeChoosability_mul_numClasses_le
import Theorems.hex_32.hex_70.Thm_LeanPool_K5MinorFreeChoosability_one_le_numComponents

open Finset Equiv Equiv.Perm WalkingCat LeanPool.K5MinorFreeChoosability

private theorem planar_bipartite_lt {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hP : IsPlanar H)
    (side : V → Bool) (hside : ∀ u v, H.Adj u v → side u ≠ side v) :
    #H.edgeFinset < 2 * Fintype.card V := by
  classical
  by_cases hdeg : ∀ v u, H.Adj v u → 2 ≤ Nat.card (H.neighborSet v)
  · by_cases h : H.edgeFinset.Nonempty
    · obtain ⟨e, he⟩ := h
      have hE : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      obtain ⟨v, u⟩ := e
      let : Nonempty H.Dart := ⟨⟨(v, u), hE⟩⟩
      obtain ⟨M⟩ := hP
      have hEuler := M.euler
      have hV := (AlonTarsi.cycleCount_le_card_nonisolated M.isRotationSystem).trans
        (Finset.card_le_univ _)
      have hF := mul_numClasses_le (SameCycle.setoid (M.rot * dartSymm H)) 4
        (AlonTarsi.four_le_card_face_of_two_le M.isRotationSystem hdeg side hside)
      have hDarts := card_dart_eq_two_mul H
      have hEdges := card_edgeSet_eq_cycleCount H
      have hComp := one_le_numComponents M.rot (dartSymm H)
      have hcount : Nat.card H.edgeSet = #H.edgeFinset := by
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
      change 4 * cycleCount (M.rot * dartSymm H) ≤ Nat.card H.Dart at hF
      unfold PlaneMap.numFaces PlaneMap.facePerm at hEuler
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      have := Fintype.card_pos (α := V)
      omega
  · push Not at hdeg
    obtain ⟨v, u, hvu, hsmall⟩ := hdeg
    have hunique : ∀ w, H.Adj v w → w = u := by
      have hd : Nat.card (H.neighborSet v) = 1 := by
        let : Nonempty (H.neighborSet v) := ⟨⟨u, hvu⟩⟩
        have := Nat.card_pos (α := H.neighborSet v)
        omega
      have := (Nat.card_eq_one_iff_unique.mp hd).1
      exact fun w hw => congrArg Subtype.val (Subsingleton.elim
        (⟨w, hw⟩ : H.neighborSet v) ⟨u, hvu⟩)
    let e : Sym2 V := s(v, u)
    let S := H.edgeFinset.erase e
    have hmem : e ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvu
    have hS := AlonTarsi.card_le_two_mul_card_verts hP side hside S
      (fun f hf => SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase hf))
    have hnmem : ¬ ∃ f ∈ S, v ∈ f := by
      rintro ⟨f, hf, hvf⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      have hvw : H.Adj v w :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase hf)
      exact (Finset.mem_erase.mp hf).1 (by rw [hunique w hvw])
    have hV : #{x | ∃ f ∈ S, x ∈ f} < Fintype.card V :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, hnmem⟩)
    have hcardS : #S = #H.edgeFinset - 1 := Finset.card_erase_of_mem hmem
    omega

private theorem planar_single_edge {V : Type*} [Fintype V] {e : Sym2 V}
    (he : ¬ e.IsDiag) : IsPlanar (SimpleGraph.fromEdgeSet {e}) := by
  classical
  let H := SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))
  have hE : H.edgeSet = {e} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext f
    simp +contextual [he]
  have hc : Nat.card H.edgeSet = 1 := by rw [hE]; exact Nat.card_unique
  obtain ⟨v, u⟩ := e
  let : Nonempty H.Dart :=
    ⟨⟨(v, u), by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, by simpa using he⟩⟩⟩
  have hrot : IsRotationSystem H 1 := by
    refine ⟨fun _ => rfl, fun d f hdf => ?_⟩
    have hd : d.edge = f.edge :=
      (Set.mem_singleton_iff.mp (hE ▸ d.edge_mem)).trans
        (Set.mem_singleton_iff.mp (hE ▸ f.edge_mem)).symm
    rcases (H.dart_edge_eq_iff d f).mp hd with rfl | h
    · exact SameCycle.refl _ _
    · rw [h] at hdf
      exact (f.snd_ne_fst hdf).elim
  refine ⟨⟨1, hrot, ?_⟩⟩
  have hcycle := card_edgeSet_eq_cycleCount H
  have hDarts := card_dart_eq_two_mul H
  have hComp := one_le_numComponents (1 : Perm H.Dart) (dartSymm H)
  have hComp' : numComponents 1 (dartSymm H) ≤ 1 := by
    obtain ⟨d⟩ := (inferInstance : Nonempty H.Dart)
    have hrel : ∀ f : H.Dart, (compSetoid 1 (dartSymm H)).r f d := by
      intro f
      have hd : d.edge = f.edge :=
        (Set.mem_singleton_iff.mp (hE ▸ d.edge_mem)).trans
          (Set.mem_singleton_iff.mp (hE ▸ f.edge_mem)).symm
      rcases (H.dart_edge_eq_iff d f).mp hd with rfl | h
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inr h)
    let : Subsingleton (Quotient (compSetoid 1 (dartSymm H))) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun f g =>
        (Quotient.sound (hrel f)).trans (Quotient.sound (hrel g)).symm⟩
    let : Nonempty (Quotient (compSetoid 1 (dartSymm H))) := ⟨Quotient.mk _ d⟩
    change Nat.card (Quotient (compSetoid 1 (dartSymm H))) ≤ 1
    rw [Nat.card_unique]
  change eulerDefect (1 : Perm H.Dart) (dartSymm H) = 0
  rw [eulerDefect, one_mul, cycleCount_one]
  omega

private theorem planar_partition_exists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ k, HasPlanarPartition G k := by
  classical
  let E := Fintype.equivFin G.edgeSet
  let f := E.symm
  let H := fun i => SimpleGraph.fromEdgeSet ({(f i : Sym2 V)} : Set (Sym2 V))
  have hdiag (i : Fin (Fintype.card G.edgeSet)) : ¬ (f i : Sym2 V).IsDiag :=
    G.not_isDiag_of_mem_edgeSet (f i).property
  have hedge (i : Fin (Fintype.card G.edgeSet)) : (H i).edgeSet = {(f i : Sym2 V)} := by
    simp +contextual [H, hdiag i]
  refine ⟨_, H, ?_, ?_, fun i => planar_single_edge (hdiag i)⟩
  · intro e
    simp only [hedge, Set.mem_singleton_iff]
    refine ⟨fun he => ⟨E ⟨e, he⟩, by simp [f]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact (f i).property
  · intro i j hij
    rw [hedge, hedge, Set.disjoint_singleton]
    exact fun h => hij (f.injective (Subtype.ext h))

theorem solution {D C : Type*} [Fintype D] [Fintype C]
    (n : ℕ) (hn : 1 ≤ n)
    (hD : Fintype.card D = n) (hC : Fintype.card C = n)
    (G : SimpleGraph (D ⊕ C)) [DecidableRel G.Adj]
    (hG : IsTannerGraph G)
    (hdeg : ∀ c : C, 8 ≤ G.degree (Sum.inr c)) :
    ¬ IsBiplanar G ∧ 3 ≤ bipartiteThickness G := by
  classical
  let I : C ↪ D ⊕ C := ⟨Sum.inr, Sum.inr_injective⟩
  have hB : G.IsBipartiteWith (Set.range (Sum.inl : D → D ⊕ C)) (Set.range I) := by
    constructor
    · simp [I, Set.disjoint_left, Set.mem_range]
    · intro v w hvw
      cases v <;> cases w
      · exact (hG.1 _ _ hvw).elim
      · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact (hG.2 _ _ hvw).elim
  have hchecks : (Set.range I).toFinset = Finset.univ.map I := by
    ext x
    simp
  have hb' : G.IsBipartiteWith
      (↑(Set.range (Sum.inl : D → D ⊕ C)).toFinset)
      (↑(Set.range I).toFinset) := by simpa only [Set.coe_toFinset] using hB
  have hLower : 8 * n ≤ #G.edgeFinset := by
    rw [← G.isBipartiteWith_sum_degrees_eq_card_edges' hb', hchecks, Finset.sum_map]
    calc
      8 * n = ∑ _ : C, 8 := by simp [hC, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun c _ => hdeg c)
  have hV : Fintype.card (D ⊕ C) = 2 * n := by simp [hD, hC, two_mul]
  let : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hUpper (H : SimpleGraph (D ⊕ C)) (hle : H ≤ G) (hp : IsPlanar H) :
      #H.edgeFinset < 4 * n := by
    let side : D ⊕ C → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have hs : ∀ v w, H.Adj v w → side v ≠ side w := by
      intro v w hvw
      cases v <;> cases w
      · exact (hG.1 _ _ (hle hvw)).elim
      · simp [side]
      · simp [side]
      · exact (hG.2 _ _ (hle hvw)).elim
    have h := planar_bipartite_lt hp side hs
    omega
  refine ⟨?_, ?_⟩
  · rintro ⟨H₁, H₂, hUnion, _, hp₁, hp₂⟩
    have hl₁ : H₁ ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp
      (hUnion ▸ Set.subset_union_left)
    have hl₂ : H₂ ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp
      (hUnion ▸ Set.subset_union_right)
    have he : G.edgeFinset = H₁.edgeFinset ∪ H₂.edgeFinset := by
      ext e
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, ← Set.mem_union, hUnion]
    have hsum := Finset.card_union_le H₁.edgeFinset H₂.edgeFinset
    rw [← he] at hsum
    have := hUpper H₁ hl₁ hp₁
    have := hUpper H₂ hl₂ hp₂
    omega
  · unfold bipartiteThickness
    refine le_csInf (planar_partition_exists G) ?_
    rintro k ⟨H, hUnion, _, hp⟩
    have he : G.edgeFinset = Finset.univ.biUnion (fun i => (H i).edgeFinset) := by
      ext e
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset] using hUnion e
    have hsum := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
      (t := fun i => (H i).edgeFinset)
    have hbound : ∑ i, #(H i).edgeFinset ≤ ∑ _ : Fin k, (4 * n - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hl : H i ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp
        (fun e he => (hUnion e).mpr ⟨i, he⟩)
      have := hUpper (H i) hl (hp i)
      omega
    rw [← he] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbound
    by_contra! hk
    have hm := Nat.mul_le_mul_right (4 * n - 1) (show k ≤ 2 by omega)
    omega
