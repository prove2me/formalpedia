-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__atTExample_du_5756c2b50046
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:56.815041+00:00
-- url     : https://prove2.me/submissions/d56c3727-3381-4802-9a75-87a3c7ba116d

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries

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
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (Dst : ℝ) (hD : 0 < Dst) : (atTExample Tau T Dst hD).du = 0 :=
  Module.finrank_zero_of_subsingleton
end Formalism.BasicNotions.Examples₂
