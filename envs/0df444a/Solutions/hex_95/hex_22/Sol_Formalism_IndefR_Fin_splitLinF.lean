-- Prove2me | solution 1 for Formalism.IndefR.Fin.splitLinF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:54.741331+00:00
-- url     : https://prove2.me/submissions/399da0e0-9351-4bf4-ac49-a14f26d0c8d8

import Definitions.hex_c4.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
import Theorems.hex_d2.hex_24.Thm_Formalism_IndefR_Fin_latLevelF
import Theorems.hex_66.hex_b7.Thm_Formalism_IndefR_Fin_placeLatDual
import Theorems.hex_c6.hex_8d.Thm_Formalism_IndefR_Fin_splitLin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Fin
namespace Formalism.IndefR.Fin
theorem _root_.solution (D : Formalism.BasicNotions.D7) : SplitLin D := splitLin_of (placeLatDual D) (latLevelF D)
end Formalism.IndefR.Fin
