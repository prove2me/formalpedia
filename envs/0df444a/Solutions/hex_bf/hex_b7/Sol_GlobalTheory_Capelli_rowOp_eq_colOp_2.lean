-- Prove2me | solution 2 for GlobalTheory.Capelli.rowOp_eq_colOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:45:13.352294+00:00
-- url     : https://prove2.me/submissions/6e713cb0-dbb1-4a32-9082-75e3037cabbc

import Mathlib
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.Capelli
variable {K σ : Type*} [CommRing K]
variable {I J I' J' : Type*}
theorem solution [Fintype J] (z : I × J → σ) (a b : I) :
    rowOp K z a b = colOp K (fun w : J × I => z w.swap) a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
