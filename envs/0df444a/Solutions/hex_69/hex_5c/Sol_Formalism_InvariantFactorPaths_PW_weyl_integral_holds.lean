-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.PW.weyl_integral_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:51:20.746263+00:00
-- url     : https://prove2.me/submissions/502eeeb8-61d5-4c72-b466-f6f4f1738ba8

import Definitions.hex_f1.hex_2c.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_SchurTraceOfHomInv
import Definitions.hex_e8.hex_d3.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_InvInv
import Definitions.hex_46.hex_cb.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_InvInt
import Definitions.hex_99.hex_b4.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeylInt
import Theorems.hex_61.hex_5c.Thm_Formalism_InvariantFactorPaths_PW_weylInt_of
import Theorems.hex_f1.hex_e0.Thm_Formalism_InvariantFactorPaths_PW_invariant_inverse_holds
import Theorems.hex_8b.hex_d1.Thm_Formalism_InvariantFactorPaths_PW_invariant_natural_holds
import Theorems.hex_28.hex_b8.Thm_Formalism_InvariantFactorPaths_PW_schurTrace_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames
namespace Formalism.InvariantFactorPaths.PW
theorem _root_.solution : WeylInt := weylInt_of invariant_natural_holds (schurTrace_of invariant_inverse_holds)
end Formalism.InvariantFactorPaths.PW
