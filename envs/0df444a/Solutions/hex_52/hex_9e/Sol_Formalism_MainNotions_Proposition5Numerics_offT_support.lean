-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.offT_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:46:52.651393+00:00
-- url     : https://prove2.me/submissions/1fa4514a-6b1c-4bd2-987f-1f8eba20553b

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {ι : Type*} {n : ℕ} (T : Set ι)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (mo : ι × Fin n →₀ ℕ) : ∀ v ∈ (offT T mo).support, v.1 ∉ T := by
  intro v hv
  rw [offT, Finsupp.support_filter, Finset.mem_filter] at hv
  exact hv.2
end Formalism.MainNotions.Proposition5Numerics
