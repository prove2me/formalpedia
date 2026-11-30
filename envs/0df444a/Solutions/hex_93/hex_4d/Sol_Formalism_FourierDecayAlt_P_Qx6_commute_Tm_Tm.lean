-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.commute_Tm_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:43.672061+00:00
-- url     : https://prove2.me/submissions/c5b0998a-c864-4aa0-bca9-fdf3b6aa5b2a

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_4b.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_E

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
theorem _root_.solution (hE : GlRel E) (u w : ℂ) {p c d : Fin n} (h1 : p ≠ c) (h2 : d ≠ p) :
    Commute (Tm E u p p) (Tm E w c d) := by
  show Commute _ ((if c = d then algebraMap ℂ A w else 0) + E c d)
  refine Commute.add_right ?_ (commute_Tm_E hE u h1 h2)
  split_ifs
  · exact (Algebra.commutes w _).symm
  · exact Commute.zero_right _
end Formalism.FourierDecayAlt.P.Qx6
