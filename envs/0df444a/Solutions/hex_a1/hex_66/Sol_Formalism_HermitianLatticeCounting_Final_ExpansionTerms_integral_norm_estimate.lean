-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.ExpansionTerms.integral_norm_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:09:23.732553+00:00
-- url     : https://prove2.me/submissions/0c80defe-9d4b-415d-acfe-fab18edd2940

import Definitions.hex_74.hex_e8.Def_Formalism_FlagUnipotentLattices_UnipotentStabiliserCharacterisation
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_ac.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegrableOnIoiTruncatedPowerMoment
import Definitions.hex_c3.hex_ae.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CircleIntegralInvSubEqZeroOfOutside
import Definitions.hex_c2.hex_e1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_NormalisationIdentity
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Theorems.hex_a2.hex_e2.Thm_Formalism_HermitianLatticeCounting_P_integral_norm_estimate_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.ExpansionTerms
namespace Formalism.HermitianLatticeCounting.Final.ExpansionTerms
theorem _root_.solution : Formalism.HermitianLatticeCounting.ExpansionTerms.AlgebraicIntegerNormGeOne := Formalism.HermitianLatticeCounting.P.integral_norm_estimate_holds
end Formalism.HermitianLatticeCounting.Final.ExpansionTerms
