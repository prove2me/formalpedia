-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.thL_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:48:44.506796+00:00
-- url     : https://prove2.me/submissions/3da06ea5-33c6-47ef-883f-c27a1f93517b

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (a b c : ℝ) (h1 : 3 / 8 * a < b / 2) (h2 : b / 2 ≤ c) : 0 < c - 3 / 8 * a := by
  linarith
end Formalism.MainNotions.Proposition5Numerics
