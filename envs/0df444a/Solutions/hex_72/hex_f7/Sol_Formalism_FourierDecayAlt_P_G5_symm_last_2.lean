-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.G5.symm_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:01.608478+00:00
-- url     : https://prove2.me/submissions/f5b96552-7563-4bfa-9ebf-5b280c25cd8f

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G5
open Formalism.FourierDecayAlt.G
theorem solution (n : ℕ) : finSumFinEquiv.symm (Fin.last n : Fin (n + 1)) = Sum.inr (0 : Fin 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
