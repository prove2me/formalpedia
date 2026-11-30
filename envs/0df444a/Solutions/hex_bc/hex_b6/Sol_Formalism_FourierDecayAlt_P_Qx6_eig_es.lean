-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.eig_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:41:53.946076+00:00
-- url     : https://prove2.me/submissions/500bfe04-1afd-4431-b259-46d28c0b0ddb

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_first_basis
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_70.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_lev_ext
import Theorems.hex_59.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_on_restricted_function

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hRR : RuleRight) (hz' : inWb k r z') (hD : IsOpen D) {J : Mx k r → E}
    (hJ : SmoothLev k r l.castSucc D J) (hr : RightEq k r z' l.castSucc D J) :
    E0 E l.castSucc hD (e0 k l) (es0 k l) (J0 hD hJ) = 0 := by
  refine lev_ext hD (fun g hg => ?_)
  rw [level_generator_on_restricted_function hD hJ _ _ hg, level_position_first_basis, level_position_last_basis]
  exact (hRR E k r z' l D J hz' hD hJ hr g hg).2.2
end Formalism.FourierDecayAlt.P.Qx6
