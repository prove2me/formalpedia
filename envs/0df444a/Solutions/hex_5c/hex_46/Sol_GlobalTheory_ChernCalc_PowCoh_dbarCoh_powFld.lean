-- Prove2me | solution 1 for GlobalTheory.ChernCalc.PowCoh.dbarCoh_powFld
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:50:32.402017+00:00
-- url     : https://prove2.me/submissions/a3a601b5-c171-4cbe-804e-0b0470213f61

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_41.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiffStatement
import Definitions.hex_67.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumTransgressionSmoothDbarClosedStatement
import Definitions.hex_c2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramConnectionPairChernFieldsLocalFrameStatement
import Definitions.hex_c2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumTransgressionIsFormStatement
import Definitions.hex_8b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumsDbarCohomologous
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_ChernCalc_PowCoh_pair_symm
import Theorems.hex_ef.hex_6b.Thm_GlobalTheory_ChernCalc_PowCoh_dbar_powFld
import Theorems.hex_fc.hex_53.Thm_GlobalTheory_ChernCalc_PowCoh_dbar_transFld
import Theorems.hex_bc.hex_b3.Thm_GlobalTheory_KS_Kunneth_pair_symm
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_PowerPullback_pair_symm
import Theorems.hex_e3.hex_7d.Thm_GlobalTheory_T_curvaturePowerSum_transgression_isForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.PowCoh
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} {r : Type} [Fintype r] [DecidableEq r]
  {G G' : M → M → Matrix r r ℂ}
namespace GlobalTheory.ChernCalc.PowCoh
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] (n : ℕ) (A : HolAtlas M n) (r : Type) [Fintype r]
    [DecidableEq r] (G G' : M → M → Matrix r r ℂ), IsGramPair A G G' → ∀ k,
    DbarCoh A (powFld A G k) (powFld A G' k) := fun M _ n A r _ _ G G' h k =>
  ⟨(GlobalTheory.T.curvaturePowerSum_transgression_isForm M n A r G G' h k).1, (GlobalTheory.T.curvaturePowerSum_transgression_isForm M n A r G' G (pair_symm h) k).1, dbar_powFld h k,
    dbar_powFld (pair_symm h) k, _, (GlobalTheory.T.curvaturePowerSum_transgression_isForm M n A r G G' h k).2, dbar_transFld h k⟩
end GlobalTheory.ChernCalc.PowCoh
