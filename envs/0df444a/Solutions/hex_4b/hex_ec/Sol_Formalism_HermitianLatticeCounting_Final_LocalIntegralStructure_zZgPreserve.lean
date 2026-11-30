-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.zZgPreserve
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:43:09.809326+00:00
-- url     : https://prove2.me/submissions/d10b0774-7213-467c-93f1-6e88520ca5d9

import Definitions.hex_6c.hex_6e.Def_Formalism_FlagUnipotentLattices_DetIndexProductHyperbolicInequality
import Definitions.hex_21.hex_4d.Def_Formalism_FlagUnipotentLattices_DetIndexProductPlacesInequalitySq
import Definitions.hex_d0.hex_a1.Def_Formalism_FlagUnipotentLattices_UnitSumBound
import Definitions.hex_58.hex_84.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LocalIntegralStructure
import Definitions.hex_7a.hex_ec.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ComplexMultiplicationRoot
import Definitions.hex_0b.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ConstantProductFormula
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Theorems.hex_55.hex_b8.Thm_Formalism_HermitianLatticeCounting_P_integer_group_preservation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
namespace Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
theorem _root_.solution : Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZgPreserve := Formalism.HermitianLatticeCounting.P.integer_group_preservation
end Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
