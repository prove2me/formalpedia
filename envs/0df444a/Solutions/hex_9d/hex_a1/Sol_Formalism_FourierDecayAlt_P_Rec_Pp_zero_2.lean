-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Rec.Pp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:13.778551+00:00
-- url     : https://prove2.me/submissions/ca6a92a6-1079-4d90-9bbe-3357d5df583c

import Definitions.hex_54.hex_4d.Def_Formalism_HermitianCurvature_Statement
import Mathlib
import Definitions.hex_b1.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SharpRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Rec
open Finset Real
theorem solution (e : ℕ → ℝ) : Pp e 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
