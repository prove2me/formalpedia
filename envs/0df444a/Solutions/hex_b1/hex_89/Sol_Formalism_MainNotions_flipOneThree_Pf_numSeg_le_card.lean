-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.numSeg_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:16:26.941266+00:00
-- url     : https://prove2.me/submissions/c07a8c02-69fb-449a-bd2a-7671085f444b

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) : numSeg TT ≤ TT.card := by
  unfold numSeg evenTops
  rw [Finset.length_sort]
  exact Finset.card_filter_le _ _
end Formalism.MainNotions.flipOneThree.Pf
