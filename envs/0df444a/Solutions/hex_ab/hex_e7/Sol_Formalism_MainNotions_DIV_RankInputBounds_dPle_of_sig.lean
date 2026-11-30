-- Prove2me | solution 1 for Formalism.MainNotions.DIV.RankInputBounds.dPle_of_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:55:46.146388+00:00
-- url     : https://prove2.me/submissions/5d914aad-d492-487e-8688-1e68c2b3dcfd

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Theorems.hex_bf.hex_ef.Thm_Formalism_MainNotions_ModuliIntegralCharts_Prov_dP_le_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.RankInputBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
namespace Formalism.MainNotions.DIV.RankInputBounds
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : ∀ d, min (X.P6.jj d) (X.P6.rk d - X.P6.jj d) ≤ D.R.m) : ConditionalKappaBounds.Rk.DPle D X :=
  fun d i _ y => X.P6.dP_le_of (h d) (D.host.g i) y
end Formalism.MainNotions.DIV.RankInputBounds
