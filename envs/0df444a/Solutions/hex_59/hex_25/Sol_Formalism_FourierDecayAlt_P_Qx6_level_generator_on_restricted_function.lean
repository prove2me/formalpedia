-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.level_generator_on_restricted_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:50:37.84556+00:00
-- url     : https://prove2.me/submissions/5779b1ce-78e3-4ba0-b55e-0addcff3a792

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_0e.hex_7b.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_good
import Theorems.hex_f0.hex_e4.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_toV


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
theorem _root_.solution (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J)
    (a b : Fin (mdim k r l.castSucc)) {g : Mx k r} (hg : g ∈ Glev k r l.castSucc ∩ D) :
    ((E0 E l.castSucc hD a b (J0 hD hJ) : (levData E l.castSucc hD).V) : Mx k r → E) g =
      EH k r (posL k r l.castSucc a) (posL k r l.castSucc b) J g := by
  unfold E0 J0
  rw [HatData.hat_toV (level_generator_good hD a b) hJ]
  exact level_restriction_apply_on _ hg
end Formalism.FourierDecayAlt.P.Qx6
