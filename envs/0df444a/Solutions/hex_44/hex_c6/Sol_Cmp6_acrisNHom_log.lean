-- Prove2me | solution 1 for Cmp6.acrisNHom_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:34.986658+00:00
-- url     : https://prove2.me/submissions/cc1743af-cdbe-4b84-85c4-137acb5ae68e

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_EqZeroOfPMulEqZero
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Theorems.hex_c7.hex_0e.Thm_Cmp6_zeroEquiv_logTerm
import Theorems.hex_38.hex_6c.Thm_Cmp6_acrisNHom_algebraMap
import Theorems.hex_07.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_log_eq_of_isAdicSum
import Theorems.hex_59.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_eq_zero_iff
import Theorems.hex_7f.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_log
import Theorems.hex_dd.hex_22.Thm_Reformulated_AutPerF_BdRPlus_eval_log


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
set_option maxHeartbeats 1000000
namespace Cmp6
theorem _root_.solution (u : Reformulated.AutPerF.Ainf l (NC l))
    (hu : Reformulated.AutPerF.Ainf.theta l (NC l) u = 1)
    (hx : u - 1 ∈ RingHom.ker (fontaineTheta (normInteger ℂ_[l]) l)) :
    acrisNHom l (Reformulated.AutPerF.Acris.log u hu) = ACris.log hx := by
  symm
  apply ACris.log_eq_of_isAdicSum
  intro k
  refine ⟨l ^ k, fun M hM => ?_⟩
  have hsum : ∑ n ∈ Finset.range M, ACris.logTerm hx n =
      acrisNHom l (algebraMap _ (Reformulated.AutPerF.Acris l (NC l))
        (Reformulated.AutPerF.Acris.logPartial M u hu)) := by
    rw [acrisNHom_algebraMap, Reformulated.AutPerF.Acris.logPartial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ACris.logTerm, zeroEquiv_logTerm l u hu hx n]
  rw [hsum, ← map_sub]
  obtain ⟨y, hy⟩ := (Reformulated.AutPerF.Acris.eval_eq_zero_iff k (Reformulated.AutPerF.Acris.log u hu -
      algebraMap _ (Reformulated.AutPerF.Acris l (NC l)) (Reformulated.AutPerF.Acris.logPartial M u hu))).1 (by
    rw [map_sub, Reformulated.AutPerF.Acris.eval_algebraMap, Reformulated.AutPerF.Acris.eval_log u hu hM, sub_self])
  rw [hy, map_mul, map_pow, map_natCast, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end Cmp6
