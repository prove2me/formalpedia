-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:22:29.823587+00:00
-- url     : https://prove2.me/submissions/35226e75-cdf2-41ce-976a-283d1c5c0258

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution : ((lEi : gl2C) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, I; 0, 0] := rfl
end GroundTheory.Automorphic.ArchWhittakerC
