-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.mulB_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:41:58.502514+00:00
-- url     : https://prove2.me/submissions/3f6c8786-0258-41e1-a8e9-49915159b8e7

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_e6.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_cd.hex_72.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_mul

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {a a' : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a)
    (ha' : SmoothFam k r L (UU Dc) a') (h : ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → a c g = a' c g) :
    mulB E L ho a = mulB E L ho a' := by
  show (sfData E L ho).hat (mulF a) = (sfData E L ho).hat (mulF a')
  apply HatData.hat_congr (sf_good_mul ho ha) (sf_good_mul ho ha')
  intro x _
  show cutP L Dc (mulF a x) = cutP L Dc (mulF a' x)
  apply (cutP_eq_iff _ _).2
  intro c hc g hg hgD
  show a c g • x c g = a' c g • x c g
  rw [h c hc g hg hgD]
end Formalism.FourierDecayAlt.P.Qx6
