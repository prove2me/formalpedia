-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Qx6.commute_Tm_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:39.388086+00:00
-- url     : https://prove2.me/submissions/687f7389-de14-4495-8169-648f99c8b898

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_26.hex_a8.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_qminor
import Theorems.hex_93.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_Tm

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
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
variable {E}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hE : GlRel E) (u w : ℂ) {p : Fin n} {t : ℕ} {a b : Fin t → Fin n}
    (ha : ∀ i, a i ≠ p) (hb : ∀ j, b j ≠ p) : Commute (Tm E u p p) (qminor E a b w) :=
  commute_qminor E _ a b w (fun i j w' => commute_Tm_Tm hE u w' (ha i).symm (hb j))
end Formalism.FourierDecayAlt.P.Qx6
