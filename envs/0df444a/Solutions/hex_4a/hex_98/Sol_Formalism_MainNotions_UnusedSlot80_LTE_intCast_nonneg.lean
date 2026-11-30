-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.intCast_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:47.282408+00:00
-- url     : https://prove2.me/submissions/c0ea5e80-fe8b-47b3-86ea-fbc6c53ffa1c

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_d3.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution (m : ℤ) : 0 ≤ v (m : K) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.cast_natCast]; exact natCast_nonneg v n
  · rw [Int.cast_neg, Int.cast_natCast, AddValuation.map_neg]; exact natCast_nonneg v n
end Formalism.MainNotions.UnusedSlot80.LTE
