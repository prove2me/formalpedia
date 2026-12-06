-- Prove2me | solution 1 for P2M_Cmp6__D_cP_3c3d8a718d23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:32.320489+00:00
-- url     : https://prove2.me/submissions/ad6bd726-e694-4af5-aad6-a44eaf4d7458

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_e1.hex_18.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PadicPeriodAlgebraMaps_CPAlgebraMapPadic
import Theorems.hex_25.hex_d7.Thm_Cmp6_awayEquiv_awayMap
import Theorems.hex_e6.hex_22.Thm_Reformulated_AutPerF_AinfInv_theta_map
import Theorems.hex_ec.hex_5f.Thm_Reformulated_AutPerF_Ainf_theta_map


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
theorem _root_.solution (y : Reformulated.AutPerF.BdRPlus l (OC l)) :
    Formalism.Per6.θD l (cP l y) = Reformulated.AutPerF.BdRPlus.thetaC l (PadicComplexInt l) y := by
  change IsPerfectoidField.awayEquiv (K := ℂ_[l]) l
      (Reformulated.AutPerF.BdRPlus.theta l (NC l) (Reformulated.AutPerF.BdRPlus.map l (e l).toRingHom y)) = _
  rw [Reformulated.AutPerF.BdRPlus.theta_map, Reformulated.AutPerF.BdRPlus.thetaC_apply]
  exact awayEquiv_awayMap l _
end Cmp6
