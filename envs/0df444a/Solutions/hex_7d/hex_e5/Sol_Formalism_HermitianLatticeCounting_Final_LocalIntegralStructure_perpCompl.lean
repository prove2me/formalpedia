-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.perpCompl
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:10:40.304039+00:00
-- url     : https://prove2.me/submissions/61da0970-6c6b-4a02-a2ba-a4c9e6bfca25

import Definitions.hex_6c.hex_6e.Def_Formalism_FlagUnipotentLattices_DetIndexProductHyperbolicInequality
import Definitions.hex_21.hex_4d.Def_Formalism_FlagUnipotentLattices_DetIndexProductPlacesInequalitySq
import Definitions.hex_d0.hex_a1.Def_Formalism_FlagUnipotentLattices_UnitSumBound
import Definitions.hex_58.hex_84.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LocalIntegralStructure
import Definitions.hex_7a.hex_ec.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ComplexMultiplicationRoot
import Definitions.hex_0b.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ConstantProductFormula
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Theorems.hex_09.hex_26.Thm_Formalism_HermitianLatticeCounting_P_orthogonal_complement_formula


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.LocalIntegralStructure.PerpCompl := Formalism.HermitianLatticeCounting.P.orthogonal_complement_formula
end Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure
