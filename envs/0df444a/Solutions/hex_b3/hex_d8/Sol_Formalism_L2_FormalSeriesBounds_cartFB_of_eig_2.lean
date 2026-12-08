-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.cartFB_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:07:10.328598+00:00
-- url     : https://prove2.me/submissions/c1e64894-8338-437c-beff-3e5ebd83d11c

import Definitions.hex_da.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfClose
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Definitions.hex_34.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEig
import Theorems.hex_0a.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_keyRes_holds
import Theorems.hex_74.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyDelta_holds
import Theorems.hex_c1.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_key_of
import Theorems.hex_a0.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lSmall_holds
import Theorems.hex_ae.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLie_projLie_of
import Theorems.hex_00.hex_62.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_projFB_of
import Theorems.hex_ab.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePSplit_split_holds
import Theorems.hex_76.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_cartFB_of_proj2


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
theorem _root_.solution (hE : RowTiePKey.KeyEigSt) : CartFBSt :=
  cartFB_of_proj2 (RowTiePProj.projFB_of RowTiePLSmall.lSmall_holds
    (RowTiePLie.projLie_of (RowTiePKey.key_of hE RowTiePKeyRes.keyRes_holds RowTiePKey.keyDelta_holds)
      RowTiePSplit.split_holds))
end Formalism.L2.FormalSeriesBounds
