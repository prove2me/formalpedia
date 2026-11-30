-- Prove2me | solution 1 for NRR.PowerDiagram.sum_areaVec_eq_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:42:04.993452+00:00
-- url     : https://prove2.me/submissions/66ff90be-97eb-4401-93b6-0e3ddad8bab7

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_af.hex_b4.Thm_NRR_PowerDiagram_bodyCellSet_inter_null
import Theorems.hex_db.hex_82.Thm_NRR_PowerDiagram_bodyCellSet_subset
import Theorems.hex_2d.hex_4b.Thm_NRR_PowerDiagram_iUnion_bodyCellSet


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution [NeZero n]
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) :
    ∑ i, areaVec K s w i = K.area := by
  have h_union : (K : Set Plane) = ⋃ i, bodyCellSet K s w i := (iUnion_bodyCellSet K s w).symm
  have h_meas : ∀ i, NullMeasurableSet (bodyCellSet K s w i) volume :=
    fun i => (bodyCellSet_isCompact K s w i).nullMeasurableSet
  have h_disj : Pairwise fun i j => volume (bodyCellSet K s w i ∩ bodyCellSet K s w j) = 0 :=
    fun i j hij => bodyCellSet_inter_null K s w hs hij
  have h_sum : volume (K : Set Plane) = ∑ i, volume (bodyCellSet K s w i) := by
    rw [h_union, MeasureTheory.measure_iUnion₀ h_disj h_meas, tsum_fintype]
  have h_finite : ∀ i ∈ Finset.univ, volume (bodyCellSet K s w i) ≠ ⊤ := by
    intro i _
    exact ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne
      (MeasureTheory.measure_mono (bodyCellSet_subset K s w i))
  have h_real := ENNReal.toReal_sum h_finite
  change ∑ i, (volume (bodyCellSet K s w i)).toReal = (volume (K : Set Plane)).toReal
  rw [← h_real, ← h_sum]
end NRR.PowerDiagram
