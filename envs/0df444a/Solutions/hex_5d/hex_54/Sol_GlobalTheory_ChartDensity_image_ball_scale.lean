-- Prove2me | solution 1 for GlobalTheory.ChartDensity.image_ball_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:05:58.195394+00:00
-- url     : https://prove2.me/submissions/bb61b0dc-a79d-4456-bd88-be88493422ba

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open scoped Pointwise
namespace GlobalTheory.ChartDensity
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : Measure V) [l.IsAddHaarMeasure]
    (L : E ≃L[ℝ] V) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    l (L '' Metric.ball 0 (s * r)) = ENNReal.ofReal (s ^ Module.finrank ℝ V) * l (L '' Metric.ball 0 r) := by
  have h : L '' Metric.ball 0 (s * r) = s • (L '' Metric.ball 0 r) := by
    rw [← Set.image_smul_comm L s _ (fun x => map_smul L s x), smul_ball hs.ne', smul_zero, Real.norm_of_nonneg hs.le]
  rw [h, Measure.addHaar_smul, abs_of_pos (by positivity)]
end GlobalTheory.ChartDensity
