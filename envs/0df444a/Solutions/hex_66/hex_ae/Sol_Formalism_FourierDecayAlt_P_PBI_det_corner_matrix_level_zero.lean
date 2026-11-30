-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.det_corner_matrix_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:08:29.646133+00:00
-- url     : https://prove2.me/submissions/d89370e4-cf7f-48b2-8f2d-850e459424cd

import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {r' : ℕ} (hr : r' = 0) (z z' : Fin (2 * r' + k + 1) → ℂ) (g : B.Mat k r') :
    (Zhat k r' z z' g).det = Q.zetaL k r' z z' (Fin.last r') g := by
  subst hr
  exact (Matrix.det_fin_one _).trans rfl
end Formalism.FourierDecayAlt.P.PBI
