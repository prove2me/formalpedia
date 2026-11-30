-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Nu_rank_eq_zero_0ebfb91a62bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:08.180846+00:00
-- url     : https://prove2.me/submissions/74d1cb9d-fb6c-440b-95c0-cd3e87fb9a6d

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Theorems.hex_dd.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (u : Unit) : ((toyZeroLatticeDatum K).Nu u).rank = 0 := zeroHLat_rank K
end Formalism.BasicNotions.Examples₂
