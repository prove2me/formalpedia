-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.nsmul_one_withTop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:45.509493+00:00
-- url     : https://prove2.me/submissions/f194ce4a-7bdd-4d46-882d-336a6b9bc997

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))
theorem solution (e : ℕ) : e • (1 : WithTop ℚ) = ((e : ℚ) : WithTop ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
