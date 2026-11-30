-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.Aux.forest_matchings
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:52:26.691273+00:00
-- url     : https://prove2.me/submissions/45115976-6ee8-4dc4-9f3e-e3cb17c24ad7

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths

open ThinningSprinkling306.ToughCycles

namespace FMAux

lemma orient_end {n : ℕ} {G : SimpleGraph (Fin n)} (P : Path G) (x : Fin n)
    (hx : x = P.first ∨ x = P.last) :
    ∃ a : Fin n, ∃ w : G.Walk a x, w.IsPath ∧ w.support.toFinset = P.vertices := by
  rcases hx with rfl | rfl
  · exact ⟨P.last, P.walk.reverse, P.isPath.reverse, by
      simp [Path.vertices, SimpleGraph.Walk.support_reverse]⟩
  · exact ⟨P.first, P.walk, P.isPath, rfl⟩

lemma orient_start {n : ℕ} {G : SimpleGraph (Fin n)} (P : Path G) (y : Fin n)
    (hy : y = P.first ∨ y = P.last) :
    ∃ b : Fin n, ∃ w : G.Walk y b, w.IsPath ∧ w.support.toFinset = P.vertices := by
  rcases hy with rfl | rfl
  · exact ⟨P.last, P.walk, P.isPath, rfl⟩
  · exact ⟨P.first, P.walk.reverse, P.isPath.reverse, by
      simp [Path.vertices, SimpleGraph.Walk.support_reverse]⟩

lemma merge {n : ℕ} {G : SimpleGraph (Fin n)} (P Q : Path G)
    (hd : Disjoint P.vertices Q.vertices) (x y : Fin n)
    (hx : x = P.first ∨ x = P.last) (hy : y = Q.first ∨ y = Q.last) (h : G.Adj x y) :
    ∃ R : Path G, R.vertices = P.vertices ∪ Q.vertices := by
  classical
  obtain ⟨a, w1, hw1, hs1⟩ := orient_end P x hx
  obtain ⟨b, w2, hw2, hs2⟩ := orient_start Q y hy
  have hsupp : (w1.append (SimpleGraph.Walk.cons h w2)).support = w1.support ++ w2.support := by
    simp [SimpleGraph.Walk.support_append]
  refine ⟨⟨a, b, w1.append (SimpleGraph.Walk.cons h w2), ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨(SimpleGraph.Walk.isPath_def _).1 hw1, (SimpleGraph.Walk.isPath_def _).1 hw2, ?_⟩
    intro u hu v hv huv
    subst huv
    have h1 : u ∈ P.vertices := by rw [← hs1]; exact List.mem_toFinset.2 hu
    have h2 : u ∈ Q.vertices := by rw [← hs2]; exact List.mem_toFinset.2 hv
    exact Finset.disjoint_left.1 hd h1 h2
  · simp only [Path.vertices]
    rw [hsupp, List.toFinset_append]
    rw [hs1, hs2]; rfl

lemma ofIndexed {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : ι → Path G)
    (hd : ∀ a b, a ≠ b → Disjoint (P a).vertices (P b).vertices)
    (hs : Finset.univ.biUnion (fun a => (P a).vertices) = W) :
    ∃ F : LinearForest G W, F.count = Fintype.card ι := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨⟨Fintype.card ι, fun i => P (e.symm i), ?_, ?_⟩, rfl⟩
  · intro i j hij
    exact hd _ _ (fun h => hij (e.symm.injective h))
  · rw [← hs]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
    · rintro ⟨a, ha⟩; exact ⟨e a, by simpa using ha⟩

lemma singletons {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ∃ F : LinearForest G W, True := by
  classical
  obtain ⟨F, -⟩ := ofIndexed (G := G) (W := W) (ι := {v // v ∈ W})
    (fun v => ⟨v.1, v.1, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩)
    (by
      intro a b hab
      simp only [Path.vertices, SimpleGraph.Walk.support_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.disjoint_singleton]
      exact fun h => hab (Subtype.ext h))
    (by
      ext v
      simp [Path.vertices])
  exact ⟨F, trivial⟩

lemma first_mem {n : ℕ} {G : SimpleGraph (Fin n)} (P : Path G) : P.first ∈ P.vertices := by
  simp [Path.vertices]

lemma last_mem {n : ℕ} {G : SimpleGraph (Fin n)} (P : Path G) : P.last ∈ P.vertices := by
  simp [Path.vertices]

/-- In a forest of minimum count, endpoints of distinct paths are nonadjacent. -/
lemma key {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} (F : LinearForest G W)
    (hmin : ∀ F' : LinearForest G W, F.count ≤ F'.count)
    (i j : Fin F.count) (hij : i ≠ j) (x y : Fin n)
    (hx : x = (F.paths i).first ∨ x = (F.paths i).last)
    (hy : y = (F.paths j).first ∨ y = (F.paths j).last) : ¬ G.Adj x y := by
  classical
  intro h
  obtain ⟨R, hR⟩ := merge (F.paths i) (F.paths j) (F.disjoint i j hij) x y hx hy h
  let P' : {k : Fin F.count // k ≠ j} → Path G := fun k => if k.1 = i then R else F.paths k.1
  have hv : ∀ k : {k : Fin F.count // k ≠ j}, (P' k).vertices =
      if k.1 = i then (F.paths i).vertices ∪ (F.paths j).vertices else (F.paths k.1).vertices := by
    intro k; simp only [P']; split_ifs <;> simp_all
  obtain ⟨F', hF'⟩ := ofIndexed (W := W) P' (by
      intro a b hab
      rw [hv a, hv b]
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hab'
      · rw [Finset.disjoint_union_left]
        exact ⟨F.disjoint _ _ (fun e => h2 e.symm), F.disjoint _ _ (fun e => b.2 e.symm)⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨F.disjoint _ _ (fun e => h1 e), F.disjoint _ _ a.2⟩
      · exact F.disjoint _ _ hab')
    (by
      refine Eq.trans ?_ F.spanning
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        rw [hv k] at hk
        split_ifs at hk with h1
        · rcases Finset.mem_union.1 hk with h2 | h2
          · exact ⟨i, h2⟩
          · exact ⟨j, h2⟩
        · exact ⟨k.1, hk⟩
      · rintro ⟨m, hm⟩
        by_cases hmj : m = j
        · refine ⟨⟨i, hij⟩, ?_⟩
          rw [hv]; simp only [if_true]
          exact Finset.mem_union_right _ (hmj ▸ hm)
        · by_cases hmi : m = i
          · refine ⟨⟨i, hij⟩, ?_⟩
            rw [hv]; simp only [if_true]
            exact Finset.mem_union_left _ (hmi ▸ hm)
          · refine ⟨⟨m, hmj⟩, ?_⟩
            rw [hv]; simp only [hmi, if_false]; exact hm)
  have hc : Fintype.card {k : Fin F.count // k ≠ j} = F.count - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have := hmin F'
  have hpos : 2 ≤ F.count := by
    rcases Nat.lt_or_ge F.count 2 with h2 | h2
    · exfalso; apply hij; ext; omega
    · exact h2
  omega

end FMAux

open Classical in
open FMAux in
theorem solution {n k : ℕ} (G : SimpleGraph (Fin n))
    (V : Fin (k + 1) → Finset (Fin n))
    (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hhall : ∀ i : Fin (k + 1), i ≠ 0 → ∀ I : Finset (Fin n), I ⊆ V 0 →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, G.Adj u w).card) :
    ∃ F : LinearForest G (V 0), ∀ i : Fin (k + 1), i ≠ 0 → MatchingInto G F.endpoints (V i) := by
  classical
  have hex : ∃ c, ∃ F : LinearForest G (V 0), F.count = c := by
    obtain ⟨F, -⟩ := singletons G (V 0); exact ⟨_, F, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  have hmin : ∀ F' : LinearForest G (V 0), F.count ≤ F'.count := by
    intro F'; rw [hF]; exact Nat.find_min' hex ⟨F', rfl⟩
  refine ⟨F, ?_⟩
  intro i hi
  -- endpoints lie in V 0
  have hendV : F.endpoints ⊆ V 0 := by
    intro u hu
    simp only [LinearForest.endpoints, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hu
    obtain ⟨m, hm⟩ := hu
    rw [← F.spanning]
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, ?_⟩
    rcases hm with rfl | rfl
    · exact first_mem _
    · exact last_mem _
  have hspec : ∀ u ∈ F.endpoints, ∃ m : Fin F.count,
      u = (F.paths m).first ∨ u = (F.paths m).last := by
    intro u hu
    simpa [LinearForest.endpoints] using hu
  let idx : Fin n → ℕ := fun u =>
    if h : ∃ m : Fin F.count, u = (F.paths m).first ∨ u = (F.paths m).last
    then (Classical.choose h).val else F.count
  have hidx : ∀ u ∈ F.endpoints, ∃ m : Fin F.count, idx u = m.val ∧
      (u = (F.paths m).first ∨ u = (F.paths m).last) := by
    intro u hu
    have h := hspec u hu
    refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
    simp only [idx, dif_pos h]
  let t : {x // x ∈ F.endpoints} → Finset (Fin n) := fun x => (V i).filter fun w => G.Adj x.1 w
  have hall : ∀ s : Finset {x // x ∈ F.endpoints}, s.card ≤ (s.biUnion t).card := by
    intro s
    set U : Finset (Fin n) := s.image Subtype.val with hU
    have hUcard : U.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hUend : U ⊆ F.endpoints := by
      intro u hu; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu; exact x.2
    set I : Finset (Fin n) := U.filter (fun u => ∀ v ∈ U, idx v = idx u → u ≤ v) with hI
    have hIU : I ⊆ U := Finset.filter_subset _ _
    have hIimg : I.image idx = U.image idx := by
      apply le_antisymm (Finset.image_subset_image hIU)
      intro m hm
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.1 hm
      have hne : (U.filter (fun v => idx v = idx u0)).Nonempty := ⟨u0, by simp [hu0]⟩
      set w := (U.filter (fun v => idx v = idx u0)).min' hne
      have hw := Finset.min'_mem _ hne
      rw [Finset.mem_filter] at hw
      refine Finset.mem_image.2 ⟨w, ?_, hw.2⟩
      rw [Finset.mem_filter]
      refine ⟨hw.1, fun v hv hv' => ?_⟩
      apply Finset.min'_le
      rw [Finset.mem_filter]; exact ⟨hv, hv'.trans hw.2⟩
    have hIinj : Set.InjOn idx I := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact le_antisymm (hu.2 v hv.1 huv.symm) (hv.2 u hu.1 huv)
    have hIcard : I.card = (U.image idx).card := by
      rw [← hIimg, Finset.card_image_of_injOn hIinj]
    have hUle : U.card ≤ 2 * (U.image idx).card := by
      apply Finset.card_le_mul_card_image
      intro b hb
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨m, hm, -⟩ := hidx u0 (hUend hu0)
      have hsub : U.filter (fun a => idx a = idx u0) ⊆ {(F.paths m).first, (F.paths m).last} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨m', hm', hx⟩ := hidx a (hUend ha.1)
        have : m' = m := Fin.ext (by omega)
        subst this
        rcases hx with h | h <;> simp [h]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hindep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      obtain ⟨mu, hmu, hxu⟩ := hidx u (hUend (hIU hu))
      obtain ⟨mv, hmv, hxv⟩ := hidx v (hUend (hIU hv))
      have hmne : mu ≠ mv := by
        intro e; subst e
        exact hne (hIinj hu hv (by rw [hmu, hmv]))
      exact key F hmin mu mv hmne u v hxu hxv hadj
    have hH := hhall i hi I (hIU.trans (hUend.trans hendV)) hindep
    have hsub : ((V i).filter fun w => ∃ u ∈ I, G.Adj u w) ⊆ s.biUnion t := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨u, huI, hadj⟩ := hw.2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hIU huI)
      exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hw.1, hadj⟩⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun x => ⟨f x, (Finset.mem_filter.1 (hf x)).1⟩, ?_, ?_⟩
  · intro a b hab
    exact hfinj (congrArg Subtype.val hab)
  · intro x
    exact (Finset.mem_filter.1 (hf x)).2
