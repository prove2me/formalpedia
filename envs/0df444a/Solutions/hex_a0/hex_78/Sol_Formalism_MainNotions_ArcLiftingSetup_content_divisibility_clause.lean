-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.content_divisibility_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:49.626315+00:00
-- url     : https://prove2.me/submissions/13316fce-eb66-4c15-83f0-2455378ba956

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_ae.hex_ad.Thm_Formalism_MainNotions_ArcLiftingSetup_content_divisibility

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution (D : Formalism.BasicNotions.D7) : adm9 D := content_divisibility
end Formalism.MainNotions.ArcLiftingSetup
