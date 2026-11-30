-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.eig_ws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:22:49.132656+00:00
-- url     : https://prove2.me/submissions/b94e40d9-9a91-4de8-b213-9941f9da4e7f

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_46.hex_d1.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_inclusion
import Theorems.hex_70.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_lev_ext
import Theorems.hex_ce.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_on_level
import Theorems.hex_59.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_on_restricted_function
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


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
    (hJ : SmoothLev k r l.castSucc D J) (hr : RightEq k r z' l.castSucc D J) (w : Fin (mdim k r l.succ)) :
    E0 E l.castSucc hD (v0 k l w) (es0 k l) (J0 hD hJ) = xbv k r z' l.succ w • J0 hD hJ := by
  refine lev_ext hD (fun g hg => ?_)
  rw [level_generator_on_restricted_function hD hJ _ _ hg, level_position_last_basis, level_position_inclusion, Submodule.coe_smul, Pi.smul_apply, restricted_function_on_level hD hJ hg]
  exact (hRR E k r z' l D J hz' hD hJ hr g hg).2.1 w
end Formalism.FourierDecayAlt.P.Qx6
