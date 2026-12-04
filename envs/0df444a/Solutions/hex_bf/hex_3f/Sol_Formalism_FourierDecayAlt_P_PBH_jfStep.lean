-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.jfStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:19:10.259479+00:00
-- url     : https://prove2.me/submissions/7aac62f5-c1ed-4111-a659-374bb08b23e4

import Definitions.hex_ef.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeMemOfHaar
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Theorems.hex_b8.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBH_mcOm
import Theorems.hex_f3.hex_3a.Thm_Formalism_FourierDecayAlt_P_PBH_jfStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : JFStep := jfStep_of mcOm
end Formalism.FourierDecayAlt.P.PBH
