-- Prove2me | solution 1 for GlobalTheory.T.chernTopDensity_eq_polarisedTopChern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:19.655621+00:00
-- url     : https://prove2.me/submissions/2f8eba0a-3911-4a97-836b-37dafc3e9be2

import Mathlib
import Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChern
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChernStatement
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_4a.hex_f7.Thm_GlobalTheory_GoodTop_chernTop_eq_mixTop
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n m : ℕ} (G : V n → Mat (fun _ : Unit => m) ℂ) (v : V n), chernTop (MvPolynomial.X ((), n)) G v = (Real.pi ^ n)⁻¹ * (mixTop fun _ => curvAt (fun u => G u ()) v).re := by
  first | exact @GlobalTheory.GoodTop.chernTop_eq_mixTop | exact GlobalTheory.GoodTop.chernTop_eq_mixTop | (intros; apply GlobalTheory.GoodTop.chernTop_eq_mixTop <;> assumption)
end _root_.GlobalTheory.T
