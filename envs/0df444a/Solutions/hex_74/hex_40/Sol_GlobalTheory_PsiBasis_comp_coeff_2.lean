-- Prove2me | solution 2 for GlobalTheory.PsiBasis.comp_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:08.690483+00:00
-- url     : https://prove2.me/submissions/2cbba4ea-92fd-47bf-ac3d-1dfbd7abca64

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
theorem solution (l : ℕ) (hl : 0 < l) (i : ℕ) (y : k⸨X⸩) (m : ℤ) :
    (comp l hl i y).coeff m = y.coeff (l * m + i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
