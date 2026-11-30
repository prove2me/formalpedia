-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.level_generator_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:44:42.282324+00:00
-- url     : https://prove2.me/submissions/e0c06e31-c036-446e-839e-b3e5bb47fee9

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_0e.hex_7b.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_good
import Theorems.hex_c7.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_apply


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hD : IsOpen D) (a b : Fin (mdim k r i)) (F : (levData E i hD).V) {g : Mx k r}
    (hg : g ∈ Glev k r i ∩ D) :
    ((E0 E i hD a b F : (levData E i hD).V) : Mx k r → E) g = EH k r (posL k r i a) (posL k r i b) F g := by
  show (((levData E i hD).hat (EH k r (posL k r i a) (posL k r i b)) F : (levData E i hD).V) : Mx k r → E) g = _
  rw [HatData.hat_apply (level_generator_good hD a b)]
  exact level_restriction_apply_on _ hg
end Formalism.FourierDecayAlt.P.Qx6
