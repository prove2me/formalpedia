-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.nP_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:37:59.983389+00:00
-- url     : https://prove2.me/submissions/80701205-aab4-480f-a8db-b0f818317434

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    8 * D.R.f * D.R.r + 4 ≤ T.nP := T.nP_eq.ge
end ParamsT
end Formalism.BasicNotions
