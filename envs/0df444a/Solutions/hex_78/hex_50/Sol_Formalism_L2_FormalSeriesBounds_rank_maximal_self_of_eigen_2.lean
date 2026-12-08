-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.rank_maximal_self_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:12:53.957678+00:00
-- url     : https://prove2.me/submissions/d40ae44f-b064-48ab-803b-6f405187627b

import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
import Theorems.hex_ce.hex_54.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_of_projection
import Theorems.hex_62.hex_32.Thm_Formalism_L2_FormalSeriesBounds_projLieSelf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt)
    (hE : RowTiePKey.KeyEigSt) : RankMaximalSelfOfNondegenerate :=
  rank_maximal_self_of_projection hV1 hFE hC0 hAdj (projLieSelf_of hE)
end Formalism.L2.FormalSeriesBounds
