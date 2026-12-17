-- Prove2me | solution 1 for GlobalTheory.GoodTop.chernTop_eq_mixTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:27:26.966058+00:00
-- url     : https://prove2.me/submissions/790debc9-f669-4a2d-bf3c-e52893f1495f

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_18.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarisedStatement
import Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChern
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ad.hex_be.Thm_GlobalTheory_T_topDegreeFormCoeff_chernPoly_eq_polarised
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop
namespace GlobalTheory.GoodTop
theorem _root_.solution {n m : ℕ} (G : V n → Mat (fun _ : Unit => m) ℂ) (v : V n) :
    chernTop (MvPolynomial.X ((), n)) G v =
      (Real.pi ^ n)⁻¹ * (mixTop fun _ => curvAt (fun u => G u ()) v).re := by
  rw [chernTop, MvPolynomial.aeval_X, GlobalTheory.T.topDegreeFormCoeff_chernPoly_eq_polarised]
end GlobalTheory.GoodTop
