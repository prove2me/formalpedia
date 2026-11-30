-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.letter_enum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:05.885369+00:00
-- url     : https://prove2.me/submissions/3f56fff4-3b4f-4957-9f5e-200bac0ca9fa

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt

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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) (i : Fin (Mj F j)) : eL F j i ∈ F.letters j :=
  Finset.orderEmbOfFin_mem _ _ _
end Formalism.MainNotions.G.symbolGeneratorData
