-- Prove2me | solution 1 for Formalism.L2.Host.q0_ne_two_and_ne_q_and_ne_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:21:39.21996+00:00
-- url     : https://prove2.me/submissions/9c9f5d06-6ca2-4fad-8bb2-93b825bfeed3

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_c0.hex_dd.Thm_Formalism_L2_Host_q0_mod_eq_one_of_dvd_condE
import Theorems.hex_07.hex_f6.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_auxiliary_prime_odd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)
namespace Formalism.L2.Host
theorem _root_.solution : AbsolutelyIrreducibleSpan.q0 D ≠ 2 ∧ AbsolutelyIrreducibleSpan.q0 D ≠ D.host.q ∧ AbsolutelyIrreducibleSpan.q0 D ≠ D.host.d := by
  have hb := D.host.qd_big
  have hq : D.host.q ∣ LevelStarExponents.condE D := by
    unfold LevelStarExponents.condE
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd : D.host.d ∣ LevelStarExponents.condE D := by
    unfold LevelStarExponents.condE
    exact dvd_mul_left _ _
  have mq := q0_mod_eq_one_of_dvd_condE D hq (by omega)
  have md := q0_mod_eq_one_of_dvd_condE D hd (by omega)
  have h2 := AbsolutelyIrreducibleSpan.auxiliary_prime_odd D
  refine ⟨fun h => by rw [h] at h2; norm_num at h2, fun h => ?_, fun h => ?_⟩
  · rw [h, Nat.mod_self] at mq
    exact absurd mq (by norm_num)
  · rw [h, Nat.mod_self] at md
    exact absurd md (by norm_num)
end Formalism.L2.Host
