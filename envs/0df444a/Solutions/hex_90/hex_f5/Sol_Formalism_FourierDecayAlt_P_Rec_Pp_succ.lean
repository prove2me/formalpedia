-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Rec.Pp_succ
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T22:06:19.194283+00:00
-- url     : https://prove2.me/submissions/e0c992eb-f72b-4f76-859e-65cb9db6fd20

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
namespace Formalism.FourierDecayAlt.P.Rec
theorem _root_.solution (e : ℕ → ℝ) (i : ℕ) : Pp e (i+1) = Pp e i * √(1 + e (i+1)) := by
  unfold Pp
  rw [Finset.prod_Icc_succ_top (by omega)]
end Formalism.FourierDecayAlt.P.Rec
