-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.sameTraceHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:04:51.888816+00:00
-- url     : https://prove2.me/submissions/86e9c79a-242c-404b-b028-49b1b7033d15

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_48.hex_46.Thm_Formalism_HermitianLatticeCounting_P_S4aux_same_trace_hypothesis
import Theorems.hex_9e.hex_0c.Thm_Formalism_HermitianLatticeCounting_P_same_trace_hypothesis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.S4
namespace Formalism.HermitianLatticeCounting.Final.S4
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.SameTraceHyp := Formalism.HermitianLatticeCounting.P.same_trace_hypothesis
end Formalism.HermitianLatticeCounting.Final.S4
