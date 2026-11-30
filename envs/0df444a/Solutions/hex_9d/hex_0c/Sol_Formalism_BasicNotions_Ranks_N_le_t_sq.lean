-- Prove2me | solution 1 for Formalism.BasicNotions.Ranks.N_le_t_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:29:13.350657+00:00
-- url     : https://prove2.me/submissions/cb91aafe-b66d-4ddf-a92c-b2d5c6b930ad

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace Ranks
theorem _root_.solution (R : Ranks) : R.N R.m ≤ R.t ^ 2 := by
  have h1 := R.rank_add_five_le
  have h2 := R.three_m_lt_t
  have h3 := R.two_le_m
  have hk : R.k ≤ R.t := by omega
  unfold Ranks.N
  nlinarith
end Ranks
end Formalism.BasicNotions
