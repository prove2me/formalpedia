-- Prove2me | solution 1 for GlobalTheory.PeakWeight.weight_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:41:58.28235+00:00
-- url     : https://prove2.me/submissions/4067a6ee-553b-4621-8fcf-5c0ed6ee4ae4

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
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_CurvMargin_phla_blockWt_cpt
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_0e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_kapW_cpt
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF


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
namespace GlobalTheory.PeakWeight
theorem _root_.solution (X : Data E r) {x : Frame X.Ψ r} (hx : IsOrth X x) (la : Wt X.Ψ r) (bb : ℝ)
    (ψ : Frame X.Ψ r → ℝ) {z : V (nd X)} (hz : z ∈ OmF X x) :
    (fun w => phla X la (cpt X x w) - bb * rhF X x w - Real.log (densF X x w) + ψ (cpt X x w)) =ᶠ[𝓝 z]
      fun w => phla X la (cpt X x w) + ((-bb) * phla X (GlobalTheory.CurvMargin.blockWt X) (cpt X x w) +
        ((-1) * phla X (kapW X) (cpt X x w) + ψ (cpt X x w))) := by
  filter_upwards [(ExF.isOpen_OmF X x).mem_nhds hz] with w hw
  rw [GlobalTheory.CurvMargin.phla_blockWt_cpt X x hx hw, IW.phla_kapW_cpt X x hx hw]
  ring
end GlobalTheory.PeakWeight
