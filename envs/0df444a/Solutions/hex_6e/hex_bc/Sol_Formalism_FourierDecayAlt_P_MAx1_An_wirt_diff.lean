-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.wirt_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:58:01.712887+00:00
-- url     : https://prove2.me/submissions/ff982a89-baf9-45f6-9b7f-f9213256e59e

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution {f : Qp r TT → ℂ} (hf : f ∈ smSub r TT) (v : M.Var r) {x : E r} (hx : x ∈ Qset r TT) :
    DifferentiableAt ℝ (wirt v (ext f)) x :=
  ((wirt_smooth hf v).differentiableOn (by simp [sm]) x hx).differentiableAt ((Qset_open r TT).mem_nhds hx)
end Formalism.FourierDecayAlt.P.MAx1.An
