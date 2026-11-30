-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_mB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:51:52.095069+00:00
-- url     : https://prove2.me/submissions/cb7a58ee-2b8c-41bc-b16d-1d22dc04010e

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
import Theorems.hex_32.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_good_mB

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
theorem _root_.solution (ho : IsOpen (UU Dc)) {t : ℕ} (a b : Fin t → Fin (mdim k r L)) (u : ℂ)
    (Ψ : (sfData E L ho).V) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r L) (hgD : g ∈ Dc c) :
    ((mB E L ho a b u Ψ : (sfData E L ho).V) : Fn k r E) c g =
      qminorOp (EH k r) (posL k r L ∘ a) (posL k r L ∘ b) u ((Ψ : Fn k r E) c) g :=
  sf_hat_apply ho (good_mB ho a b u) Ψ hc hg hgD
end Formalism.FourierDecayAlt.P.Qx6
