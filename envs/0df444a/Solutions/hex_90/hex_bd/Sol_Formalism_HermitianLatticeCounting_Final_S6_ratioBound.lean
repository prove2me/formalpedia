-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S6.ratioBound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:16:30.942884+00:00
-- url     : https://prove2.me/submissions/5aa552c4-a59f-47a5-a57a-8fd7f070e0bb

import Definitions.hex_f3.hex_2e.Def_Formalism_FlagUnipotentLattices_LiftUnitaryFixesBase
import Definitions.hex_03.hex_d7.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LiftingDecomposition
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Theorems.hex_df.hex_16.Thm_Formalism_HermitianLatticeCounting_P_ratio_bound_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.S6
namespace Formalism.HermitianLatticeCounting.Final.S6
theorem _root_.solution : Formalism.HermitianLatticeCounting.S6.RatioBound := Formalism.HermitianLatticeCounting.P.ratio_bound_alt
end Formalism.HermitianLatticeCounting.Final.S6
