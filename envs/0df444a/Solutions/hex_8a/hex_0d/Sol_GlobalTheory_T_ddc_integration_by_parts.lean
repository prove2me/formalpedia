-- Prove2me | solution 1 for GlobalTheory.T.ddc_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:17:08.571344+00:00
-- url     : https://prove2.me/submissions/8c3e1194-78dc-4122-8ccf-da9c78343c82

import Mathlib
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByPartsStatement
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_CxForm_ByParts_integral_fn_mul_ddc
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (n : ℕ) (A : HolAtlas M n) (g : M → ℝ),
    A.SmoothOn Set.univ (fun y => (g y : ℂ)) → ∀ ψ : A.Fld, A.IsForm ψ → A.integral (A.fn g * A.ddc ψ) = A.integral (A.ddc (A.fn g) * ψ) := by
  first | exact @GlobalTheory.CxForm.ByParts.integral_fn_mul_ddc | exact GlobalTheory.CxForm.ByParts.integral_fn_mul_ddc | (intros; apply GlobalTheory.CxForm.ByParts.integral_fn_mul_ddc <;> assumption)
end _root_.GlobalTheory.T
