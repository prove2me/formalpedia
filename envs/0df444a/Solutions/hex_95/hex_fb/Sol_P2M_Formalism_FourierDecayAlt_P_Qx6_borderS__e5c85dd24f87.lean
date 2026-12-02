-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:31.828069+00:00
-- url     : https://prove2.me/submissions/c9258b51-7bd3-40e5-b357-d7c6643879ef

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_72.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_qminor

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
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hB : BorderS) (hE : GlRel E) (hv : IsBorder e es v) (u : ℂ) :
    qminor E (bS v es) (bS v es) u = Tm E (u - (m : ℂ)) es es * qminor E v v u -
        ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
          (E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) u * E (v w) es) := by
  rw [hB A n m E e es v hE hv u, (commute_Tm_qminor hE (u - (m : ℂ)) u hv.2.2.2 hv.2.2.2).eq]
end Formalism.FourierDecayAlt.P.Qx6
