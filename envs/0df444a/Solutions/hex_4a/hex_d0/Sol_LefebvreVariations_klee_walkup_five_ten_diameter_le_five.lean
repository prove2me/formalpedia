-- Prove2me | solution 1 for LefebvreVariations.klee_walkup_five_ten_diameter_le_five
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T09:28:01.447752+00:00
-- url     : https://prove2.me/submissions/8a3933bd-d0e8-41b7-8583-a8bdb31fc775
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_09.hex_8c.Thm_KleeWalkup67_FiveStep_theorem_2_8_bounded
import Theorems.hex_8e.hex_dc.Thm_KleeWalkup67_FiveStep_remark_3_4_one_dm2_one
import Theorems.hex_9c.hex_fe.Thm_KleeWalkup67_FiveStep_middle_face_model
import Theorems.hex_71.hex_5e.Thm_KleeWalkup67_FiveStep_lemma_4_2
import Theorems.hex_b3.hex_a7.Thm_KleeWalkup67_FiveStep_proposition_4_1

open KleeWalkup67.FiveStep
open scoped RealInnerProductSpace

/-- A bounded one-dimensional face through a vertex is the segment from that vertex
to a farthest point of the face. -/
private theorem edge_as_segment {d n : ℕ}
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {b : Fin n → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsFace a b F) (hdim : dim F = 1)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hxF : x ∈ F) : ∃ q, F = segment ℝ x q := by
  obtain ⟨_, I, hI⟩ := hF
  have hsub : F ⊆ Hirsch.Hpoly a b := fun z hz => (hI ▸ hz : z ∈ faceOf a b I).1
  have hrepr : F = (⋂ i, {z | ⟪a i, z⟫ ≤ b i}) ∩ (⋂ i ∈ I, {z | ⟪a i, z⟫ = b i}) := by
    ext z
    simp [hI, faceOf, Hirsch.Hpoly]
  have hclosed : IsClosed F := by
    rw [hrepr]
    exact (isClosed_iInter fun i => isClosed_le (innerSL ℝ (a i)).continuous continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (innerSL ℝ (a i)).continuous continuous_const)
  have hconv : Convex ℝ F := by
    rw [hrepr]
    exact (convex_iInter fun i => convex_halfSpace_le (innerSL ℝ (a i)).toLinearMap.isLinear (b i)).inter
      (convex_iInter₂ fun i _ => convex_hyperplane (innerSL ℝ (a i)).toLinearMap.isLinear (b i))
  have hcompact := Metric.isCompact_of_isClosed_isBounded hclosed (hB.subset hsub)
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hxF⟩ (f := dist x) (by fun_prop)
  refine ⟨q, Set.Subset.antisymm ?_ (hconv.segment_subset hxF hq)⟩
  intro z hz
  have hdist := isMaxOn_iff.mp hmax z hz
  by_cases hqx : q = x
  · subst q
    have hxz : x = z := dist_le_zero.mp (by simpa using hdist)
    rw [← hxz]
    exact left_mem_segment ℝ x x
  have hline : Collinear ℝ F := collinear_iff_finrank_le_one.mpr
    (by rw [← direction_affineSpan]; exact hdim.le)
  have htriple : Collinear ℝ ({x, z, q} : Set _) :=
    hline.subset (Set.insert_subset hxF (Set.insert_subset hz (Set.singleton_subset_iff.mpr hq)))
  rcases htriple.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h.mem_segment
  · have heq := h.symm.dist_add_dist
    have hqz : q = z := dist_le_zero.mp (by linarith)
    rw [← hqz]
    exact right_mem_segment ℝ x q
  · have he := (mem_extremePoints_iff_forall_segment.mp hx).2 q (hsub hq) z (hsub hz) h.mem_segment
    rw [he.resolve_left hqx]
    exact left_mem_segment ℝ x q

theorem solution
    (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ)
    (hF : IsFacetPresentation a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b)) :
    Hirsch.DiamLE (Hirsch.Hpoly a b) 5 := by
  intro u hu v hv
  obtain ⟨c, e, hFc, hBc, hS, x, hx, y, hy, transfer, disjoint⟩ :=
    theorem_2_8_bounded (by decide) (by decide) a b hF hB u v hu hv
  have hD : IsDantzigFigure c e x y :=
    ⟨hFc, hx, hy, hS.2 x hx, hS.2 y hy, disjoint (by decide)⟩
  obtain ⟨K, hK⟩ := remark_3_4_one_dm2_one (d := 5) (by decide) c e x y hD hS hBc
  obtain ⟨n, hnlo, hnhi, normals, bounds, _, hmodel, hsimple, hbounded, _, _, propertyA⟩ :=
    middle_face_model (d := 5) (by decide) c e x y hD hS hBc K hK
  have hn : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  have hA := propertyA.mp (lemma_4_2 hn normals bounds hmodel hbounded hsimple)
  obtain ⟨_, hx0, hy2⟩ := hK.2.2
  have h0 : IsFace c e (K 0) ∧ dim (K 0) = 1 := hK.1 0
  have h1 : IsFace c e (K 1) ∧ dim (K 1) = 3 := hK.1 1
  have h2 : IsFace c e (K 2) ∧ dim (K 2) = 1 := hK.1 2
  obtain ⟨x', hfirst⟩ := edge_as_segment h0.1 h0.2 hBc hx hx0
  obtain ⟨y', hlastRev⟩ := edge_as_segment h2.1 h2.2 hBc hy hy2
  have hlast : K 2 = segment ℝ y' y := hlastRev.trans (segment_symm ℝ y y')
  apply transfer 5
  apply proposition_4_1 (d := 5) (by decide) c e x y hD hS hBc x' y' (K 1)
  · simpa only [← hfirst] using h0
  · exact h1
  · simpa only [← hlast] using h2
  · simpa only [← hfirst] using hK.2.1 0 1 (by decide)
  · simpa only [← hlast] using hK.2.1 1 2 (by decide)
  · exact hA
