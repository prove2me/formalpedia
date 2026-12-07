-- Prove2me | solution 2 for Formalism.L2.Pj.algebraMap_CAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:15.208136+00:00
-- url     : https://prove2.me/submissions/3fbb0de2-6fb5-4cbd-a174-5976566c00b4

import Mathlib
import Definitions.hex_55.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_AlgebraMapCAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open MvPolynomial
variable {K : Type} [Field K]
theorem solution (σ : K →+* ℂ) (c : K) : (show ℂ from algebraMap K (CAt σ) c) = σ c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
