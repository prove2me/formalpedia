-- Prove2me | solution 1 for GlobalTheory.CellDens.meas_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:14:04.478199+00:00
-- url     : https://prove2.me/submissions/60ebc11a-0c07-4555-b527-6097ed984de8

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_50.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntriesStatement
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_ef.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselBigCellCoordinatesUniqueStatement
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExpInjectiveStrictUpperTriangularStatement
import Definitions.hex_0a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobeniusStatement
import Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSurjectiveSkewStatement
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeImageOfSqrtTwoIsometricLinearEquivStatement
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSummaStatement
import Definitions.hex_52.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoBallMeanBigCellWeightStatement
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens
variable {k r : ℕ}
namespace GlobalTheory.CellDens
theorem _root_.solution {E F : Type} [MetricSpace E] [ProperSpace E] [TopologicalSpace F] [T2Space F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {f : E → F} {x : E} {ρ : ℝ} (hf : ContinuousOn f (Metric.ball x ρ)) :
    MeasurableSet (f '' Metric.ball x ρ) := by
  have h : IsSigmaCompact (Metric.ball x ρ) := by
    have := (Metric.isOpen_ball (x := x) (ε := ρ)).locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  obtain ⟨K, hK, hU⟩ := h.image_of_continuousOn hf
  rw [← hU]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
end GlobalTheory.CellDens
