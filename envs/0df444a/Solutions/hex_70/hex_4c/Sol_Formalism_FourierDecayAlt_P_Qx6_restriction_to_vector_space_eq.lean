-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.restriction_to_vector_space_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:24.890945+00:00
-- url     : https://prove2.me/submissions/fefb2622-8be1-4547-9251-846beda353f7

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_66.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_ext
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_62.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_apply
import Theorems.hex_ce.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_on_level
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
theorem _root_.solution (hW : WeylLevelElementFacts) (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J) :
    (sfData E l.succ (ho1 l hD)).toV (res1 k r l J) (restriction_to_next_level_smooth hW hJ) =
      mulB E l.succ (ho1 l hD) (aG k l) (rho E hW l hD (J0 hD hJ)) := by
  refine sf_ext _ (fun c hc g hg hgD => ?_)
  rw [mulB_apply _ (sf_aG l) _ hc hg hgD, rho_apply hW l hD _ hc hg hgD, restricted_function_on_level hD hJ (pt_mem hW l hc hg hgD)]
  exact cutP_on (res1 k r l J) hc hg hgD
end Formalism.FourierDecayAlt.P.Qx6
