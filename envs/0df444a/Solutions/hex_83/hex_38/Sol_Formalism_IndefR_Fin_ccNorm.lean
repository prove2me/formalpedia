-- Prove2me | solution 1 for Formalism.IndefR.Fin.ccNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:46:31.16946+00:00
-- url     : https://prove2.me/submissions/c5f887f3-f2ff-437c-807b-a82f8a2b449b

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_53.hex_89.Thm_Formalism_MainNotions_UnusedSlot33_HK_normK_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField FractionalIdeal
open Formalism Formalism.IndefR Formalism.IndefR.Fin
namespace Formalism.IndefR.Fin
theorem _root_.solution : Formalism.BasicNotions.CcNorm := by
  intro R H
  rw [← coeIdeal_mul]
  have h := Formalism.MainNotions.UnusedSlot33.HK.normK_holds H H.ccK H.ccK_ne_bot
  rw [show (H.ccE : Ideal (𝓞 H.E)) = Ideal.map (algebraMap (𝓞 H.K) (𝓞 H.E)) H.ccK from rfl, h,
    coeIdeal_span_singleton, map_natCast]
end Formalism.IndefR.Fin
