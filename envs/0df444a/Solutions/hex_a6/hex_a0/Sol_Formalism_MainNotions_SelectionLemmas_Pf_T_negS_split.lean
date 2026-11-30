-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.negS_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:39.912861+00:00
-- url     : https://prove2.me/submissions/b35b0d1d-465e-44f8-8425-d7ceea3ae767

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution (la : Fin (r + K) → ℤ) :
    negS la = ∑ c : Fin r, max (-la (Fin.castAdd K c)) 0 + ∑ c : Fin K, max (-la (Fin.natAdd r c)) 0 := by
  unfold negS; rw [Fin.sum_univ_add]
end Formalism.MainNotions.SelectionLemmas.Pf.T
