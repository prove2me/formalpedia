-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.splitUT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:42.169433+00:00
-- url     : https://prove2.me/submissions/7dd50062-325b-4ce0-8eff-e471626889c6

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution : SplitUT := fun m w => ⟨eSp w, fSp_mp w, fun p => upper_fSp w p⟩
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
