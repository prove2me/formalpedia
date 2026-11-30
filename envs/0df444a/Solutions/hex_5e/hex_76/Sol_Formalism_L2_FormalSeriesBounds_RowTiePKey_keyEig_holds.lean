-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.keyEig_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:54.828901+00:00
-- url     : https://prove2.me/submissions/a2267c4b-72c9-486c-9db1-abf2fbc7fcca

import Definitions.hex_25.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigD
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
import Definitions.hex_25.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyJoint
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
import Theorems.hex_f9.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_keyEig_of
import Theorems.hex_52.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyTeich_teich_holds
import Theorems.hex_59.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_jointEig_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution : KeyEigSt := RowTiePKeyEig.keyEig_of RowTiePKeyTeich.teich_holds jointEig_holds
end Formalism.L2.FormalSeriesBounds.RowTiePKey
