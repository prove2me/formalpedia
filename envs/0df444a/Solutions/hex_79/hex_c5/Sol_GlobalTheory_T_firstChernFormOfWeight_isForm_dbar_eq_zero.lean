-- Prove2me | solution 1 for GlobalTheory.T.firstChernFormOfWeight_isForm_dbar_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:57.523933+00:00
-- url     : https://prove2.me/submissions/aa0d847b-f1b0-47fa-ba06-861efa2c0180

import Mathlib
import Definitions.hex_38.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormOfWeightIsFormDbarEqZero
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormOfWeightIsFormDbarEqZeroStatement
import Theorems.hex_c8.hex_c9.Thm_GlobalTheory_ChernCalc_FirstChernW_c1W_isForm_and_dbar_eq_zero
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (L : LB X.X) (ψ : Weight X.str σ L), ψ.IsCInf → (atlas X σ).IsForm (fld (atlas X σ) (c1W ψ)) ∧ (atlas X σ).dbar (fld (atlas X σ) (c1W ψ)) = 0 := by
  first | exact @GlobalTheory.ChernCalc.FirstChernW.c1W_isForm_and_dbar_eq_zero | exact GlobalTheory.ChernCalc.FirstChernW.c1W_isForm_and_dbar_eq_zero | (intros; apply GlobalTheory.ChernCalc.FirstChernW.c1W_isForm_and_dbar_eq_zero <;> assumption)
end _root_.GlobalTheory.T
