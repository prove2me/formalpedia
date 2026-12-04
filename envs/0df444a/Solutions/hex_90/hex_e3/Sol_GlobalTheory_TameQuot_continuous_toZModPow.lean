-- Prove2me | solution 1 for GlobalTheory.TameQuot.continuous_toZModPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:29.416614+00:00
-- url     : https://prove2.me/submissions/841477f2-af3f-4800-8d2a-0ba0f20c1d3b

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {l : ℕ} [Fact l.Prime] (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[l] → ZMod (l ^ n)) := by
  refine continuous_of_continuousAt_zero (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n)) ?_
  rw [ContinuousAt, map_zero, nhds_discrete (ZMod (l ^ n)), Filter.tendsto_pure]
  have hl : (0 : ℝ) < (l : ℝ) ^ (-n : ℤ) :=
    zpow_pos (Nat.cast_pos.mpr (Fact.out : l.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[l]) hl] with x hx
  rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow] at hx
  exact hx
end GlobalTheory.TameQuot
