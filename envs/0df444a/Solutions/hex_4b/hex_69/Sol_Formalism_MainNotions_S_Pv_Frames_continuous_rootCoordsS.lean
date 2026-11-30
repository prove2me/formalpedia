-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.continuous_rootCoordsS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:55.941082+00:00
-- url     : https://prove2.me/submissions/55029cdd-b020-4283-aaa0-7aa3e00f4b47

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (S : Finset (Fin (r + 1) × Fin (r + 1))) :
    Continuous (fun (x : Mt k r) (q : S) => flagMat k r z (Matrix.of x) q.1.1 q.1.2) := by
  refine continuous_pi fun q => ?_
  unfold flagMat
  split_ifs with hi h2
  · have hc : Continuous fun a : Mt k r => Matrix.of a *ᵥ fvec k r z q.1.2 :=
      Continuous.matrix_mulVec continuous_id continuous_const
    exact (continuous_apply (eI k r ⟨q.1.1.val, hi⟩)).comp hc
  · exact continuous_const
  · exact continuous_const
end Formalism.MainNotions.S.Pv.Frames
