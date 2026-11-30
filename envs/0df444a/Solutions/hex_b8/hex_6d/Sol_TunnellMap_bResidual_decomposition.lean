-- Prove2me | solution 1 for TunnellMap.bResidual_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:14:55.249828+00:00
-- url     : https://prove2.me/submissions/06e50bf9-eaa8-40be-8083-82207ba63949

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_f4.hex_db.Thm_TunnellMap_FreeInvolution_signAct_signOf_canonicalRepresentative

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution (x : BResidual n) :
    signActB (bResidualSign x)
        (canonicalBResidualRepresentative ((bResidualInvolution n).orbit x)) = x :=
  (bResidualInvolution n).signAct_signOf_canonicalRepresentative bResidualLexKey
    bResidualLexKey_injective x
end TunnellMap
