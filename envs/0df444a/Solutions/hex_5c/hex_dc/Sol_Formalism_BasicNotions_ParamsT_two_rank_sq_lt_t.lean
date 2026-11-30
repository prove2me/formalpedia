-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.two_rank_sq_lt_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:30:14.890391+00:00
-- url     : https://prove2.me/submissions/32618b69-e80e-46dd-8b25-f7768360df92

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_88.hex_58.Thm_Formalism_BasicNotions_ParamsT_t_ge_fourth_power_rank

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
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) (hr : 0 < D.R.r) :
    2 * D.R.r ^ 2 + 2 < D.R.t := by
  have h := T.t_ge_fourth_power_rank
  have h1 : D.R.r ^ 2 ≤ D.R.r ^ 4 := Nat.pow_le_pow_right hr (by norm_num)
  have h2 : 1 ≤ D.R.r ^ 2 := Nat.one_le_pow _ _ hr
  omega
end ParamsT
end Formalism.BasicNotions
