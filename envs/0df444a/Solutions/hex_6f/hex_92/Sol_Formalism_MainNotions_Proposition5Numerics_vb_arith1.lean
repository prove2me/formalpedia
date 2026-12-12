-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.vb_arith1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:21.93555+00:00
-- url     : https://prove2.me/submissions/0719666a-1d2e-4ea9-90fb-cdde85fb98b8

import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB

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
theorem _root_.solution (T s c : ℝ) (hc : 0 ≤ c) : T - s / 2 - 60 * c ≤ T - s / 8 - 3 / 8 * s - 24 * c := by linarith
end Formalism.MainNotions.Proposition5Numerics
