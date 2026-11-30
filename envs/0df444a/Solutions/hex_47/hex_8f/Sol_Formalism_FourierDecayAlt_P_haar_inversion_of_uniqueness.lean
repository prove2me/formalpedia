-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.haar_inversion_of_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:57:12.257687+00:00
-- url     : https://prove2.me/submissions/73bb192d-6798-4a65-948d-540ce0b5565f

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_af.hex_a5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlochKatoDuality
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Theorems.hex_13.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x1_haarInvFromUnique
import Theorems.hex_b4.hex_dd.Thm_UpperTheory_Reformulated_B_BlochKatoDuality_haarInvFromUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.B2.HaarInvFromUnique := B2x1.haarInvFromUnique
end Formalism.FourierDecayAlt.P
