-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.cL_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:01:40.504712+00:00
-- url     : https://prove2.me/submissions/de80d02a-4bb1-4b25-bca7-aa28850f795f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_17.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_An_zLC_dir
import Theorems.hex_8a.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx1_An_conj_dl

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
theorem _root_.solution (v w : M.Var r) : cL w (dirE v) = dl v w := by
  unfold cL
  split_ifs
  · rw [ContinuousLinearMap.coe_restrictScalars', zLC_dir]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, zLC_dir, conj_dl]
end Formalism.FourierDecayAlt.P.MAx1.An
