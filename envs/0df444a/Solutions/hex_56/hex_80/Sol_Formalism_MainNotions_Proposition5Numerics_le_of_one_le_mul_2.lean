-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.le_of_one_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T01:03:52.920493+00:00
-- url     : https://prove2.me/submissions/100c308f-3d19-4e25-aa5d-876bb8edaf05

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul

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
theorem _root_.solution (l d t : ℝ) (hl : 1 ≤ l) (hd : 0 ≤ d) (h : l * d ≤ t) : d ≤ t := by nlinarith
end Formalism.MainNotions.Proposition5Numerics
