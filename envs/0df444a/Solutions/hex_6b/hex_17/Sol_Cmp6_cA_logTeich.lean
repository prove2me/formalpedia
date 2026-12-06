-- Prove2me | solution 1 for Cmp6.cA_logTeich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:27.794072+00:00
-- url     : https://prove2.me/submissions/b4ac4e2e-53d9-425a-aa6c-b10e1b47c402

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_EqZeroOfPMulEqZero
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Theorems.hex_44.hex_c6.Thm_Cmp6_acrisNHom_log
import Theorems.hex_dd.hex_0c.Thm_Cmp6_cA_apply
import Theorems.hex_19.hex_67.Thm_Cmp6_tiltMap_eq
import Theorems.hex_b0.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_log_congr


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
open _root_.WittVector
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (η : Reformulated.AutPerF.tateModule l (OC l))
    (h : PreTilt.untilt (Formalism.Per6.tiltMap l η.1) = 1) :
    cA l (Reformulated.AutPerF.Acris.logTeich η) = ACris.periodT h := by
  have hu : Reformulated.AutPerF.Ainf.theta l (NC l)
      (Reformulated.AutPerF.Ainf.teich l (Formalism.Per6.tiltMap l η.1)) = 1 := by
    rw [Reformulated.AutPerF.Ainf.theta_teich]; exact h
  rw [cA_apply, Reformulated.AutPerF.Acris.map_logTeich, Reformulated.AutPerF.Acris.logTeich,
    Reformulated.AutPerF.Acris.log_congr _ hu (by rw [Reformulated.AutPerF.tateModule.coe_map, tiltMap_eq])]
  exact acrisNHom_log l _ hu (ACris.mu_mem_ker h)
end Cmp6
