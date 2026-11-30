-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.pK_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:12.645987+00:00
-- url     : https://prove2.me/submissions/d8c81455-d954-4477-be6a-f2e3546b7934

import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RS
theorem _root_.solution : (p : R.Kf) ≠ 0 := by
  obtain ⟨hS, hw, -, -⟩ := R.std
  haveI := hS.frac_O
  have hO : (p : R.O) ≠ 0 := by
    rw [← hS.w_sq]
    exact pow_ne_zero _ hw.ne_zero
  intro h
  apply hO
  apply IsFractionRing.injective R.O R.Kf
  rw [map_zero, map_natCast]
  exact h
end RS
end Formalism.MainNotions.flipOneThree.Pf
