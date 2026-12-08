-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.local_fourth_of_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:06:56.917998+00:00
-- url     : https://prove2.me/submissions/2ba3ac95-71ee-45b5-a6b3-7223597150fb

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Theorems.hex_ce.hex_22.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4One

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : LocalOrderBound) : LocalBoundAtIdentity := by
  intro X _ O _ _ _ _ S hSq hD hn
  exact ⟨fun j0 g hg hr => h X O S hSq hD hn j0 g hg hr, fun c => loc4One S.w c⟩
end Formalism.MainNotions.ColumnSystems.Pf
