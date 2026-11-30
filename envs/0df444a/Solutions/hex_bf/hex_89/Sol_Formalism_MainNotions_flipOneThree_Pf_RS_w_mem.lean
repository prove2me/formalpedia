-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.w_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:18.385957+00:00
-- url     : https://prove2.me/submissions/c6be2a7c-df51-48fa-bb6f-ed0239ce3939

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
theorem _root_.solution : R.w ∈ IsLocalRing.maximalIdeal R.O := by
  have hs := R.std
  unfold UnramifiedQuadraticSetting at hs
  exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hs.2.1.not_isUnit)
end RS
end Formalism.MainNotions.flipOneThree.Pf
