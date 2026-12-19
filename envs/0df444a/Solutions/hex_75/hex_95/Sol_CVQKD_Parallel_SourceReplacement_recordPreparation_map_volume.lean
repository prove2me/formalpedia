-- Prove2me | solution 1 for CVQKD.Parallel.SourceReplacement.recordPreparation_map_volume
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:20.384477+00:00
-- url     : https://prove2.me/submissions/33a4bf94-d4da-46a2-ba06-bb3dbca20a2a

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e8.hex_6d.Thm_CVQKD_Parallel_SourceReplacement_preparation_map_volume

noncomputable section

/-! Equality of complete classical/Eve outputs when PM is sampled in its native
modulation coordinates, including arbitrary common measurable event processing. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (p : Parameter) :
    Measure.map (recordPreparation n p) (volume.prod volume) =
      ENNReal.ofReal ((p.val ^ (2 * n))⁻¹) •
        ((volume : Measure (Outcome n)).prod volume) := by
  have h := Measure.map_prod_map (volume : Measure (Outcome n))
    (volume : Measure (Outcome n)) (preparationMeasurableEquiv n p).measurable
    (measurable_id : Measurable (id : Outcome n → Outcome n))
  change _ = Measure.map (recordPreparation n p) (volume.prod volume) at h
  rw [← h, Measure.map_id]
  change (Measure.map (preparation n p) volume).prod volume = _
  rw [preparation_map_volume, Measure.prod_smul_left]
