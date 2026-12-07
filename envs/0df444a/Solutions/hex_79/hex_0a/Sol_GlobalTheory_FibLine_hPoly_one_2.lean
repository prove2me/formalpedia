-- Prove2me | solution 2 for GlobalTheory.FibLine.hPoly_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:59.395737+00:00
-- url     : https://prove2.me/submissions/59fc590b-3343-4012-8b9c-b13554eeb59e

import Mathlib
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HPolyAddTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open GlobalTheory GlobalTheory.FibLine
theorem solution : hPoly 1 = X 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
