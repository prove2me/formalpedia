-- Prove2me | solution 1 for FirstPassageLinearTransport.eventually_half_le_reciprocalMaximum_halfShell_correction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:36:35.610611+00:00
-- url     : https://prove2.me/submissions/009d102d-645a-4cd7-a1a9-e5793ef9a466

import Definitions.hex_f0.hex_d9.Def_FirstPassageLinearTransport_SharpJointExceptionalOrders
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Definitions.hex_d3.hex_59.Def_FirstPassageLinearTransport_FixedJointExceptionalOrder
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_46.hex_5c.Thm_FirstPassageLinearTransport_mem_firstBadLandingEnvelope
import Theorems.hex_5b.hex_f5.Thm_FirstPassageLinearTransport_mem_generatedFirstBadSources
import Theorems.hex_58.hex_db.Thm_FirstPassageLinearTransport_mem_landingBad
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ff.hex_0d.Thm_FirstPassageLinearTransport_mem_shrinkingFeasibleTimes
import Theorems.hex_79.hex_d6.Thm_FirstPassageLinearTransport_mem_shrinkingFirstBadSourcesAtRank
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_07.hex_0c.Thm_FirstPassageLinearTransport_mem_timeoutFirstBadSourcesAtRank
import Theorems.hex_7f.hex_c0.Thm_FirstPassageLinearTransport_mem_timeoutHighFirstBadSourcesAtRank
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_8a.hex_4f.Thm_FirstPassageLinearTransport_rawFirstPassageTime_self
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_87.hex_5b.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_self
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_firstBadLandingEnvelope
attribute [local simp] FirstPassageLinearTransport.mem_generatedFirstBadSources
attribute [local simp] FirstPassageLinearTransport.mem_landingBad
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFeasibleTimes
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_timeoutFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_timeoutHighFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.rawFirstPassageTime_self
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcutFirstPassageTime_self
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    ∀ᶠ M : ℕ in atTop,
      (1 / 2 : ℝ) ≤
        1 - reciprocalMaximumConstant / ((M / 2 : ℕ) : ℝ) := by
  let N : ℕ := ⌈max 1 (2 * reciprocalMaximumConstant)⌉₊
  have hhalfT : Tendsto (fun M : ℕ => M / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have hlarge := (tendsto_atTop.1 hhalfT) N
  filter_upwards [hlarge] with M hM
  have hceil : max 1 (2 * reciprocalMaximumConstant) ≤ (N : ℝ) := by
    dsimp [N]
    exact Nat.le_ceil _
  have hden1 : 1 ≤ ((M / 2 : ℕ) : ℝ) := by
    have : 1 ≤ N := by
      exact_mod_cast (le_max_left (1 : ℝ) _ |>.trans hceil)
    exact_mod_cast this.trans hM
  have hdenPos : 0 < ((M / 2 : ℕ) : ℝ) := zero_lt_one.trans_le hden1
  have hK : 2 * reciprocalMaximumConstant ≤ ((M / 2 : ℕ) : ℝ) := by
    have hKN : 2 * reciprocalMaximumConstant ≤ (N : ℝ) :=
      (le_max_right _ _).trans hceil
    have hNM : (N : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hM
    exact hKN.trans hNM
  have hdiv : reciprocalMaximumConstant /
      ((M / 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hdenPos).2
    nlinarith
  linarith
end FirstPassageLinearTransport
