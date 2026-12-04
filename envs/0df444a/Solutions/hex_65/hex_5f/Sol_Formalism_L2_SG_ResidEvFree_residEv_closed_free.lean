-- Prove2me | solution 1 for Formalism.L2.SG.ResidEvFree.residEv_closed_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:43:52.940368+00:00
-- url     : https://prove2.me/submissions/4ebafd71-abeb-4099-8367-aac44859fc58

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Theorems.hex_8c.hex_96.Thm_Formalism_L2_SG_ResidEvFree_residEv_free
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ResidEvFree
namespace Formalism.L2.SG.ResidEvFree
theorem _root_.solution (𝒞 : FamClass) : Closed 𝒞 fun Fm _ => S.ResidEv Fm :=
  Closed.of_class fun Fm _ _ => residEv_free Fm
end Formalism.L2.SG.ResidEvFree
