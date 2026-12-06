-- Prove2me | solution 1 for GlobalTheory.PeakWeight.muF_ball_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:46.21267+00:00
-- url     : https://prove2.me/submissions/ce803d6a-90bd-4966-8165-0972d3d15006

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallWeightPotentialDensityBoundsStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormsTransportToOrthonormalChartOriginStatement
import Definitions.hex_d7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOriginStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBoundStatement
import Definitions.hex_31.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulusStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallExtendByZeroInvariantStatement
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturationStatement
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantExtensionMeasurableContDiffOnChartStatement
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Theorems.hex_14.hex_da.Thm_GlobalTheory_T_chartBall_weightPotential_density_bounds
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeight
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) {x : Frame X.Ψ r} (hx : IsOrth X x) :
    muF X x (Metric.ball 0 (1 / (100 * (r : ℝ) ^ 2)) ∩ OmF X x) < ⊤ := by
  have hO : MeasurableSet (OmF X x) := (ExF.isOpen_OmF X x).measurableSet
  have hB : MeasurableSet (Metric.ball (0 : V (nd X)) (1 / (100 * (r : ℝ) ^ 2)) ∩ OmF X x) :=
    measurableSet_ball.inter hO
  rw [muF, withDensity_apply _ hB]
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.exp ((X.Ψ.card : ℝ) * r))) hB
    fun z hz => ?_) ?_
  · obtain ⟨-, -, -, h1, h2⟩ := GlobalTheory.T.chartBall_weightPotential_density_bounds E r X 0 x z hx (mem_ball_zero_iff.1 hz.1).le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log h2]
    exact Real.exp_le_exp.2 (abs_le.1 h1).2
  · rw [setLIntegral_const]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ((Measure.restrict_apply_le _ _).trans (measure_mono Set.inter_subset_left)).trans_lt
      measure_ball_lt_top
