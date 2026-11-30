-- Prove2me | solution 1 for Kyprianou.Ch05.positiveQuadrantRectangleNeighborhoodV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:50:43.356272+00:00
-- url     : https://prove2.me/submissions/3dafeca5-4537-4081-b540-2500b0dbfb33

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
/-- Choose a rectangle strictly within an open metric ball and the positive quadrant. -/
theorem solution
    (G : Set (Real × Real)) (hG : IsOpen G) (z : Real × Real)
    (hz : z ∈ G ∩ (Ioi (0 : Real) ×ˢ Ioi (0 : Real))) :
    ∃ a A b B : Real, 0 < a ∧ a < A ∧ 0 < b ∧ b < B ∧
      (Ioc a A ×ˢ Ioc b B) ∈ nhds z ∧
      Ioc a A ×ˢ Ioc b B ⊆ G ∩ (Ioi 0 ×ˢ Ioi 0) := by
  have hop : IsOpen (G ∩ (Ioi (0 : Real) ×ˢ Ioi (0 : Real))) :=
    hG.inter (isOpen_Ioi.prod isOpen_Ioi)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hop z hz
  let d := min (r/2) (min (z.1/2) (z.2/2))
  have hz1 : 0 < z.1 := hz.2.1
  have hz2 : 0 < z.2 := hz.2.2
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hdx : d ≤ z.1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdy : d ≤ z.2/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z.1-d,z.1+d,z.2-d,z.2+d,by linarith,by linarith,by linarith,
    by linarith,?_,?_⟩
  · apply prod_mem_nhds
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self
  · intro p hp
    apply hball
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
