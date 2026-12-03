-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:28.425144+00:00
-- url     : https://prove2.me/submissions/c095155a-8c3d-4e7b-8667-be4542adce83

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnNontrivial := by
  intro r TT
  have hx : ((fun _ => (1 : ℂ)), (((|TT| + 1 : ℝ)) : ℂ)) ∈ Qset r TT := by
    refine ⟨fun l => one_ne_zero, ?_⟩
    show TT < Complex.normSq (((|TT| + 1 : ℝ)) : ℂ)
    rw [Complex.normSq_ofReal]
    nlinarith [abs_nonneg TT, le_abs_self TT]
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 := congrArg (fun f : SmQ r TT => (f : Qp r TT → ℂ) ⟨_, hx⟩) h
  simp at h1
end Formalism.FourierDecayAlt.P
