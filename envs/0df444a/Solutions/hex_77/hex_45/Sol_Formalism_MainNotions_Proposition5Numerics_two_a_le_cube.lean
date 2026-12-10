-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.two_a_le_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:23.79627+00:00
-- url     : https://prove2.me/submissions/2ee060eb-923b-48a1-a387-b651d7c31c82

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq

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
theorem _root_.solution (a : ℝ) (h : 2 ≤ a) : 2 * a ≤ a ^ 3 := by nlinarith [sq_nonneg a]
end Formalism.MainNotions.Proposition5Numerics
