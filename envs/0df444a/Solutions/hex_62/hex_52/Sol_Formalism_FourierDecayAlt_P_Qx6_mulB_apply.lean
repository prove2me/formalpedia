-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.mulB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:41:42.39933+00:00
-- url     : https://prove2.me/submissions/55e75beb-df70-4422-ad4b-675dd4747e42

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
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
variable {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {a : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a) (Ψ : (sfData E L ho).V)
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r L) (hgD : g ∈ Dc c) :
    ((mulB E L ho a Ψ : (sfData E L ho).V) : Fn k r E) c g = a c g • (Ψ : Fn k r E) c g :=
  sf_hat_apply ho (sf_good_mul ho ha) Ψ hc hg hgD
end Formalism.FourierDecayAlt.P.Qx6
