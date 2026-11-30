-- Prove2me | solution 1 for Formalism.IndefR.Fin.diffKPrincipal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:35:11.480952+00:00
-- url     : https://prove2.me/submissions/b6144717-8066-4795-8591-3596564ddadd

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Theorems.hex_7d.hex_95.Thm_Formalism_MainNotions_UnusedSlot33_HK_diffK_holds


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
theorem _root_.solution : Formalism.BasicNotions.DiffKPrincipal := by
  intro R H
  obtain ⟨β, hβ, heq⟩ := Formalism.MainNotions.UnusedSlot33.HK.diffK_holds H
  rw [heq, coeIdeal_span_singleton]
  congr 1
end Formalism.IndefR.Fin
