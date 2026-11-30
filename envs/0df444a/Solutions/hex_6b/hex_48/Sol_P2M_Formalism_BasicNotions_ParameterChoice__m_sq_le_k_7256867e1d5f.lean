-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__m_sq_le_k_7256867e1d5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:36:32.442461+00:00
-- url     : https://prove2.me/submissions/0fcaab04-3a98-4172-93b2-cb5cb671b57c

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank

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
namespace ParameterChoice'
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) : D.R.m ^ 2 ≤ D.R.k := by
  have h1 : (1 : ℝ) ≤ L.sc.L := by
    unfold Scale.L
    exact Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have h2 := P.k_ge_m2L
  have h3 : (0 : ℝ) ≤ (D.R.m : ℝ) ^ 2 := by positivity
  have h4 : (D.R.m : ℝ) ^ 2 ≤ (D.R.k : ℝ) := by nlinarith
  exact_mod_cast h4
end ParameterChoice'
end Formalism.BasicNotions
