-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.beyond44_of_restRawTail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:17.738132+00:00
-- url     : https://prove2.me/submissions/86bb9adf-9d7f-47de-99ca-4e37fbf69fd5

import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Theorems.hex_0b.hex_50.Thm_Formalism_MainNotions_ColumnSystems_Pf_lemma44_of_raw_tail_kept
import Theorems.hex_b3.hex_58.Thm_Formalism_MainNotions_ColumnSystems_Pf_restKeptBL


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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hRT : RestRawTail) : BinomialRatioBeyondThreshold := lemma44_of_raw_tail_kept hRT restKeptBL
end Formalism.MainNotions.ColumnSystems.Pf
