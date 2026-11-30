-- Prove2me | solution 1 for Kyprianou.Ch05.interiorStripRectangleNeighborhoodV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:30:59.805513+00:00
-- url     : https://prove2.me/submissions/6acf74b4-7785-4426-984c-5e5f3ab5cbc7

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Positive interior-strip rectangles form a local neighbourhood basis. -/
theorem solution (G : Set (Real × Real)) (hG : IsOpen G) (z : Real × Real)
    (hz : z ∈ G ∩ (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)) :
    ∃ a A b B : Real, 0 < a ∧ a < A ∧ 0 < b ∧ b < B ∧ B < 1 ∧
      (Ioc a A ×ˢ Ico b B) ∈ nhds z ∧
      Ioc a A ×ˢ Ico b B ⊆ G ∩ (Ioi 0 ×ˢ Ioo 0 1) := by
  have hop : IsOpen (G ∩ (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)) :=
    hG.inter (isOpen_Ioi.prod isOpen_Ioo)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hop z hz
  let d := min (r/2) (min (z.1/2) (min (z.2/2) ((1-z.2)/2)))
  have hz1 : 0 < z.1 := hz.2.1
  have hz2 : 0 < z.2 := hz.2.2.1
  have hz3 : z.2 < 1 := hz.2.2.2
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by linarith)))
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hdx : d ≤ z.1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdy : d ≤ z.2/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdu : d ≤ (1-z.2)/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨z.1-d,z.1+d,z.2-d,z.2+d,by linarith,by linarith,by linarith,
    by linarith,by linarith,?_ ,?_⟩
  · apply prod_mem_nhds
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ico_self
  · intro p hp
    apply hball
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
