-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.p_not_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:32.312851+00:00
-- url     : https://prove2.me/submissions/aa246632-40da-4e37-bf38-8d0e668e293a

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RS
theorem _root_.solution : ¬ IsUnit (p : R.O) := by
  have hs := R.std
  unfold UnramifiedQuadraticSetting at hs
  rw [← hs.1.w_sq]
  intro h
  exact hs.2.1.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self R.w two_ne_zero) h)
end RS
end Formalism.MainNotions.flipOneThree.Pf
