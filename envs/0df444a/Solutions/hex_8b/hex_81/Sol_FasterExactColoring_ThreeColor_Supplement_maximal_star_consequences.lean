-- Prove2me | solution 1 for FasterExactColoring.ThreeColor.Supplement.maximal_star_consequences
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:44:39.4127+00:00
-- url     : https://prove2.me/submissions/f1388b72-1e4c-4bc1-9968-026ec7719523

import Definitions.hex_7c.hex_97.Def_FasterExactColoring_ThreeColor_Supplement_StarPackings
open FasterExactColoring.ThreeColor FasterExactColoring.ThreeColor.Supplement Finset

private theorem memFold {n : ℕ} (g : Star n → Finset (Fin n)) (v : Fin n) (L : List (Star n)) (A : Finset (Fin n)) :
    v ∈ L.foldl (fun X s => X ∪ g s) A ↔ v ∈ A ∨ ∃ s ∈ L, v ∈ g s := by
  induction L generalizing A with
  | nil => simp
  | cons s L ih => simp [List.foldl_cons, ih]; tauto

private theorem threeLeaves {n : ℕ} (G : GraphInput n) (A : Finset (Fin n)) (v : Fin n)
    (h : ¬ degreeIn G A v ≤ 2) : ∃ s : Star n, s.center = v ∧ s.leaves ⊆ A ∧ s.valid G := by
  have hc : 3 ≤ (A.filter (G.graph.Adj v)).card := by change ¬ (A.filter _).card ≤ 2 at h; omega
  obtain ⟨B,hB,hm⟩ := exists_subset_card_eq hc
  exact ⟨⟨v,B⟩,rfl,hB.trans (filter_subset ..),hm,fun hv => (G.graph.loopless.irrefl v) (mem_filter.mp (hB hv)).2,fun w hw => (mem_filter.mp (hB hw)).2⟩

theorem solution {n : ℕ} (P : Restricted n) (K : StarPackings n)
    (_hP : P.valid) (_ht : P.terminal) (hK : K.valid P) :
  (∀ v ∈ P.S \ K.firstVertices, degreeIn P.G (P.S \ K.firstVertices) v ≤ 2) ∧
  (∀ u ∈ P.U \ K.secondCenters, degreeIn P.G (K.remainingS P) u ≤ 2) := by
  have sep {x} (hx : x ∈ P.U) : x ∉ P.S := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
  constructor
  · intro v hv; by_contra hg
    obtain ⟨s,rfl,hs,hg⟩ := threeLeaves _ _ _ hg
    have sub : s.verts ⊆ P.S \ K.firstVertices := insert_subset hv hs
    exact hK.2.2.1 s hg (sub.trans sdiff_subset) (disjoint_left.mpr fun x hx => (mem_sdiff.mp (sub hx)).2)
  · intro u hu; by_contra hg
    obtain ⟨s,rfl,hs,hg⟩ := threeLeaves _ _ _ hg
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    refine hK.2.2.2.2.2 s hg hu ?_ (disjoint_left.mpr ?_)
    · intro x hx; obtain ⟨hx,h⟩ := mem_sdiff.mp (hs hx); exact mem_sdiff.mpr ⟨hx, fun he => h (mem_union_left _ he)⟩
    · intro x hx hx'
      obtain ⟨z,hz,hxz⟩ := ((memFold Star.verts x K.second ∅).mp hx').resolve_left (notMem_empty x)
      obtain ⟨_,hzu,hzl⟩ := hK.2.2.2.1 z hz
      rcases mem_insert.mp hx with rfl | hxl <;> rcases mem_insert.mp hxz with hxc | hzc
      · apply hn; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,hxc.symm⟩)
      · exact sep hu (mem_sdiff.mp (hzl hzc)).1
      · exact sep (hxc ▸ hzu) (mem_sdiff.mp (hs hxl)).1
      · apply (mem_sdiff.mp (hs hxl)).2; apply mem_union_right
        exact (memFold Star.leaves x K.second ∅).mpr (.inr ⟨z,hz,hzc⟩)
