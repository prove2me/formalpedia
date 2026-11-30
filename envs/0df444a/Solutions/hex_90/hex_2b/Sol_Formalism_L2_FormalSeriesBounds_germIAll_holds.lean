-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.germIAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:51.158624+00:00
-- url     : https://prove2.me/submissions/d352c95b-1fb3-4817-94a8-7d3d53f27e8f

import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Theorems.hex_8e.hex_73.Thm_Formalism_L2_FormalSeriesBounds_germI_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : GermIAllSt := fun _ _ _ _ _ _ _ _ Y => germI_holds Y
end Formalism.L2.FormalSeriesBounds
