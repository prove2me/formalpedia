-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.letter_weight_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:41.887798+00:00
-- url     : https://prove2.me/submissions/f904c26d-a136-4630-9656-11fa2a1c634c

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hp : 1 < p) (i : Fin (Mj F j)) : 0 < omL F j p i := pow_pos (by omega) _
end Formalism.MainNotions.G.symbolGeneratorData
