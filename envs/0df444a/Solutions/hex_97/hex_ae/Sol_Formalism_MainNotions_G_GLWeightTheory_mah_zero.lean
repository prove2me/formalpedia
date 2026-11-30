-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:09:59.336314+00:00
-- url     : https://prove2.me/submissions/a745687b-352b-466f-98a8-4f39af93a8cf

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (f : ℕ → ℚ) : mah f 0 = f 0 := rfl
end Formalism.MainNotions.G.GLWeightTheory
