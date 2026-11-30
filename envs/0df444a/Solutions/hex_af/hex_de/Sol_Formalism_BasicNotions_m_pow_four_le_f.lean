-- Prove2me | solution 1 for Formalism.BasicNotions.m_pow_four_le_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:01:18.676762+00:00
-- url     : https://prove2.me/submissions/97e8a7bb-7153-4b5e-9a04-4daef83c86bc

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Theorems.hex_45.hex_f8.Thm_Formalism_BasicNotions_m_pow_four_le_n

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.MainNotions
namespace Formalism.BasicNotions
theorem _root_.solution {D : D7} (L : SizeData₂ D) (h : SizesAt L) : D.R.m ^ 4 ≤ D.R.f := by
  obtain ⟨hN, hM, -⟩ := h
  have h4 := m_pow_four_le_n L hN hM
  show D.R.m ^ 4 ≤ 2 * D.R.n
  first
    | omega
    | linarith
end Formalism.BasicNotions
