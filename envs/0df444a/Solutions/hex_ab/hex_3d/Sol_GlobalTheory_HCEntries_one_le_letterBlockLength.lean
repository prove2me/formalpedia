-- Prove2me | solution 1 for GlobalTheory.HCEntries.one_le_letterBlockLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:58:15.311337+00:00
-- url     : https://prove2.me/submissions/70aace09-39b3-4aeb-b191-1bcd8738bfe0

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HCEntries
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.HCEntries
theorem _root_.solution (D : D7) : (1 : ℝ) ≤ D.R.t := by
  have : 1 ≤ D.R.t := by have := D.R.three_m_lt_t; omega
  exact_mod_cast this
end GlobalTheory.HCEntries
