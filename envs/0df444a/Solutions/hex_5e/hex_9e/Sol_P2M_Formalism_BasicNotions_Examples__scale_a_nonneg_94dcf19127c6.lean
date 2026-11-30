-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__scale_a_nonneg_94dcf19127c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:58.671058+00:00
-- url     : https://prove2.me/submissions/5a7b0ac2-0321-4a4f-a225-ad95ff344b95

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc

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
open Formalism.BasicNotions
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (sc : Scale) : 0 ≤ sc.a := by
  unfold Scale.a Scale.b
  have := sc.one_lt_alt
  positivity
end Formalism.BasicNotions.Examples₂
