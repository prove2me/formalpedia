-- Prove2me | solution 2 for GlobalTheory.SubmeanChart.pnorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:02:34.023801+00:00
-- url     : https://prove2.me/submissions/0e0408c3-c670-4c19-9a19-cec338f3116e

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChartStatement
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_fd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMeanValueFlagChartInvariantMeasure
import Theorems.hex_a8.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_pnorm_eq
import Theorems.hex_0b.hex_fd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_pnorm_eq__d17dff18dae0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubmeanChart
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) :
    X.pnorm la P x = ‖P x‖ * X.nfac la x := by
  first
  | exact (P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_pnorm_eq__d17dff18dae0 la P x)
  | (intros; exact (P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_pnorm_eq__d17dff18dae0 la P x))
  | (apply P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_pnorm_eq__d17dff18dae0 <;> first | assumption | infer_instance)
