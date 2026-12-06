-- Prove2me | solution 1 for Cmp6.ker_theta_eq_span_symm_tBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:03:41.63825+00:00
-- url     : https://prove2.me/submissions/16026ea6-d5b1-4a25-893c-c038721659ea

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
import Theorems.hex_13.hex_32.Thm_GroundTheory_PAdicHodge_irreducible_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution :
    RingHom.ker (Reformulated.AutPerF.BdRPlus.theta l (OC l)) = Ideal.span {(cPd l).symm (tBdR l)} :=
  (Reformulated.AutPerF.BdRPlus.irreducible_iff _).1
    ((MulEquiv.irreducible_iff (f := (cPd l).symm)).2 irreducible_tBdR)
end Cmp6
