-- Prove2me | solution 1 for GlobalTheory.CasimirNumber.rhoSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:15:31.072759+00:00
-- url     : https://prove2.me/submissions/e88e97d2-307b-4580-b4bb-4661fa7be34d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
import Theorems.hex_96.hex_1d.Thm_GlobalTheory_CasimirNumber_sum_range_sub_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.CasimirNumber
namespace GlobalTheory.CasimirNumber
theorem _root_.solution (n : ℕ) : rhoSq n = (n : ℚ) * ((n : ℚ) ^ 2 - 1) / 12 := by
  unfold rhoSq
  rw [sum_range_sub_sq]
  ring
end GlobalTheory.CasimirNumber
