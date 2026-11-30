-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.letter_enum_position_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:09.086298+00:00
-- url     : https://prove2.me/submissions/d21569ac-c958-4e63-8b0f-0c7ce185a458

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_91.hex_a1.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mem_letters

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (i : Fin (Mj F j)) : posOf n' (eL F j i) ∈ F.TT :=
  (Finset.mem_filter.1 (letter_enum_mem_letters F j i)).2
end Formalism.MainNotions.G.symbolGeneratorData
