-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:23.981312+00:00
-- url     : https://prove2.me/submissions/08a13350-f356-42c3-b23f-561d12a9ebed

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_e1.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_wirt
import Theorems.hex_7b.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx1_An_euler_euler
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnComm := by
  intro r TT v w
  apply LinearMap.ext; intro f
  apply Subtype.ext; funext q
  simp only [Module.End.mul_apply]
  rw [euler_euler, euler_euler]
  by_cases h : v = w
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h),
      wirt_wirt v w (Qset_open r TT) (f.2 : ContDiffOn ℝ sm (ext (f : Qp r TT → ℂ)) (Qset r TT)) q.2]
    ring
end Formalism.FourierDecayAlt.P
