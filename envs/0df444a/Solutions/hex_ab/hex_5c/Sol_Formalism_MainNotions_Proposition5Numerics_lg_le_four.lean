-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.lg_le_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:32.005573+00:00
-- url     : https://prove2.me/submissions/d6445d3a-2594-44a3-a445-e096d1672966

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (p r n : ℕ) (a : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hpa : (p : ℝ) ≤ a) (hn : (n : ℝ) + r ≤ a ^ 3) :
    lg p r n ≤ 4 * Real.logb p a := by
  unfold lg
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : (0 : ℝ) < (n : ℝ) + r := by linarith
  have ha : (0 : ℝ) < a := by linarith
  have h1 : Real.logb p ((n : ℝ) + r) ≤ Real.logb p (a ^ 3) := Real.logb_le_logb_of_le hp1 hpos hn
  have h2 : Real.logb p (a ^ 3) = 3 * Real.logb p a := by
    rw [show a ^ 3 = a ^ (3 : ℝ) by norm_cast, Real.logb_rpow_eq_mul_logb_of_pos ha]
  have h3 : 1 ≤ Real.logb p a := by
    rw [← Real.logb_self_eq_one hp1]
    exact Real.logb_le_logb_of_le hp1 (by linarith) hpa
  linarith
end Formalism.MainNotions.Proposition5Numerics
