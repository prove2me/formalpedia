-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Sz3.Icc_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:19.608613+00:00
-- url     : https://prove2.me/submissions/be94c425-8a50-4db8-a569-d399c8b4270b

import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Sz3
open Finset Formalism.FourierDecayAlt.Sz
theorem solution (n : ℕ) : Icc 1 n = Ioc 0 n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
