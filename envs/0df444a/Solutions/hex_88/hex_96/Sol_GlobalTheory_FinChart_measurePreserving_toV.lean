-- Prove2me | solution 1 for GlobalTheory.FinChart.measurePreserving_toV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:49:10.521755+00:00
-- url     : https://prove2.me/submissions/d25d4030-f252-4098-8c0a-5c71e084807f

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Theorems.hex_f4.hex_8b.Thm_GlobalTheory_volume_preserving_ofLp_complex
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.FinChart
open scoped ContDiff ENNReal
open GlobalTheory
open GlobalTheory.FinChart
variable {D : ℕ}
namespace GlobalTheory.FinChart
theorem _root_.solution : MeasurePreserving (toV D) :=
  MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin D → ℂ)).symm
    (volume_preserving_ofLp_complex (Fin D))
end GlobalTheory.FinChart
