-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.mp_of_vaddInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:55:48.976262+00:00
-- url     : https://prove2.me/submissions/25c272a6-d600-4b32-a94f-9e992fd05a5c

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution {Y : Type} [AddCommGroup Y] [MeasurableSpace Y] [MeasurableAdd Y] (ν : Measure Y) (Δ : AddSubgroup Y)
    [VAddInvariantMeasure Δ Y ν] (y : Y) (hy : y ∈ Δ) : MeasurePreserving (fun z => y + z) ν ν := by
  refine ⟨measurable_const_add y, ?_⟩
  ext u hu
  rw [Measure.map_apply (measurable_const_add y) hu]
  exact VAddInvariantMeasure.measure_preimage_vadd (⟨y, hy⟩ : Δ) hu
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
