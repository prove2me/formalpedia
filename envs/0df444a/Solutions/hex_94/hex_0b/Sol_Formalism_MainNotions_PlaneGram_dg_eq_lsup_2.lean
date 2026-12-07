-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.dg_eq_lsup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:34.604481+00:00
-- url     : https://prove2.me/submissions/a162fdcd-b34c-4a76-8279-ff71bdb52cce

import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_5f.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DigitPartMonomial
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial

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
variable {K : Type} [Field K]
theorem solution {σ : Type} (f : (σ →₀ ℕ) → K) : dg f = lsup fun α => monomial α (f α) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
