-- Prove2me | solution 1 for Formalism.L2.SG.ResidEvFree.splitsE_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:05:13.554723+00:00
-- url     : https://prove2.me/submissions/f62b005b-d241-4669-9e00-099f6d446da8

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Theorems.hex_74.hex_1e.Thm_Formalism_MainNotions_J_ncard_places
import Theorems.hex_49.hex_79.Thm_Formalism_MainNotions_J_pI_max
import Theorems.hex_5b.hex_2c.Thm_Formalism_MainNotions_J_pI_ne_bot
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard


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
open Ideal NumberField IsDedekindDomain
namespace Formalism.L2.SG.ResidEvFree
theorem _root_.solution (D : D7) (i : Fin 2) : S.SplitsCompl D.host.E (D.host.g i) := by
  have hp := D.host.g_prime i
  refine S.splitsCompl_of_ncard _ _ hp ?_
  have h := D.nd.g_split i
  have e := Formalism.MainNotions.J.ncard_places D.host.E (D.host.g i) hp
  have := Formalism.MainNotions.J.pI_max (D.host.g i) hp
  rw [← IsDedekindDomain.coe_primesOverFinset (Formalism.MainNotions.J.pI_ne_bot _ hp) (𝓞 D.host.E), Set.ncard_coe_finset, ← e]
  exact h
end Formalism.L2.SG.ResidEvFree
