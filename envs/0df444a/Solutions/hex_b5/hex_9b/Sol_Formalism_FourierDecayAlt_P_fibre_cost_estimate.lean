-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fibre_cost_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:07:41.972148+00:00
-- url     : https://prove2.me/submissions/d26f9620-9853-4036-92eb-364279c89e57

import Definitions.hex_79.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfUnitWords
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
import Theorems.hex_ca.hex_c0.Thm_Formalism_FourierDecayAlt_P_c6_fib_cost_of_pieces
import Theorems.hex_fb.hex_cb.Thm_Formalism_FourierDecayAlt_P_fibre_unit_normalization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Manifold Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C6.FibCost := c6_fib_cost_of_pieces fibre_unit_normalization
end Formalism.FourierDecayAlt.P
