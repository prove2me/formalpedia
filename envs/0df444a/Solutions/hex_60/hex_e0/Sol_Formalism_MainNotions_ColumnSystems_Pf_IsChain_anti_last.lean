-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.IsChain.anti_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:23.616139+00:00
-- url     : https://prove2.me/submissions/b7ba4725-982b-480a-990e-325ecffa0987

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_a4.hex_8c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Strip_anti_left
import Theorems.hex_34.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_Strip_anti_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace IsChain
theorem _root_.solution {N r : ℕ} {LL : ChainLetters (N + 1)} {ka : Fin (N + 1 + 1) → Fin r → ℤ}
    (h : IsChain LL ka) : Antitone (ka (Fin.last (N + 1))) := by
  have hs := h.2 (Fin.last N)
  rw [← Fin.succ_last]
  split_ifs at hs with hv
  · exact hs.anti_left
  · exact hs.anti_right
end IsChain
end Formalism.MainNotions.ColumnSystems.Pf
