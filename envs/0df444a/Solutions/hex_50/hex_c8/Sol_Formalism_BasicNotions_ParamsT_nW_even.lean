-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.nW_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:26:40.566979+00:00
-- url     : https://prove2.me/submissions/f5457773-b192-4a04-b604-aeb849e4f96e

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : Even T.nWn :=
  (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) T.nW_dvd))
end ParamsT
end Formalism.BasicNotions
