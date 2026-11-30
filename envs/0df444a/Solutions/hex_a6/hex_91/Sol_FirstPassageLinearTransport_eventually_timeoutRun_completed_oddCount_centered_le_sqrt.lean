-- Prove2me | solution 1 for FirstPassageLinearTransport.eventually_timeoutRun_completed_oddCount_centered_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:31:46.609511+00:00
-- url     : https://prove2.me/submissions/6df36502-3fc5-462b-b9f4-3582f31b6ea4

import Definitions.hex_94.hex_c8.Def_FirstPassageLinearTransport_TimeoutRawClock
import Definitions.hex_8c.hex_30.Def_FirstPassageLinearTransport_TimeoutTrajectoryProfile
import Theorems.hex_b5.hex_0e.Thm_FirstPassageLinearTransport_completed_oddCount_centered_le
import Theorems.hex_5a.hex_de.Thm_FirstPassageLinearTransport_one_le_timeoutProfileRoot
import Theorems.hex_87.hex_5b.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_self
import Theorems.hex_8a.hex_4f.Thm_FirstPassageLinearTransport_rawFirstPassageTime_self
import Theorems.hex_24.hex_42.Thm_FirstPassageLinearTransport_eventually_two_shrinkingSwitchRank_le_timeoutSupportRoot
import Theorems.hex_37.hex_5f.Thm_FirstPassageLinearTransport_eventually_timeoutRun_prefix_oddCount_centered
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
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
import Theorems.hex_2c.hex_73.Thm_FirstPassageLinearTransport_timeoutTimeSupportConstant_pos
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
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons


attribute [local simp] FirstPassageLinearTransport.shortcutFirstPassageTime_self
attribute [local simp] FirstPassageLinearTransport.rawFirstPassageTime_self

set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {Amax c beta : ℝ}
    (P : MovingEndpointParameterPackage Amax c beta)
    {A : ℕ → ℝ}
    (hbuffer : Tendsto (sharpMovingRankBuffer A) atTop atTop) :
    ∀ᶠ M : ℕ in atTop, ∀ {n elapsed q v : ℕ},
      TimeoutRecertificationRun P.run.toTimeoutHigh P.K₀
        (movingTerminalRank A M) M (shrinkingSwitchRank P.Cswitch M)
        n elapsed q →
      orbit elapsed n = 2 ^ q →
      v ≤ q → v ≤ shrinkingSwitchRank P.Cswitch M →
      ∀ j : ℕ, j ≤ elapsed + v →
        |(oddCount n j : ℝ) - (j : ℝ) / 2| ≤
          timeoutCompletedOddTrajectorySupportConstant
              P.run.toTimeoutHigh P.Cswitch *
            Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2)) := by
  filter_upwards [eventually_timeoutRun_prefix_oddCount_centered P hbuffer,
      eventually_two_shrinkingSwitchRank_le_timeoutSupportRoot
        P.run.toTimeoutHigh P.Cswitch_pos.le,
      eventually_ge_atTop (1 : ℕ)]
    with M hbase hswitch hM
  intro n elapsed q v hrun heq hvq hvS j hj
  let root := Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2))
  let E := timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch * root
  let F := (E + Real.log 2) / Real.log 3
  have hcompleted := completed_oddCount_centered_le
    (S := shrinkingSwitchRank P.Cswitch M) (F := F)
    heq hvq hvS (fun u hu => by simpa [F, E, root] using hbase hrun u hu)
    j hj
  have hroot1 : 1 ≤ root := by
    simpa [root] using one_le_timeoutProfileRoot hM
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    (Real.log_two_lt_d9.trans (by norm_num)).le
  have htime0 := timeoutTimeSupportConstant_pos
    P.run.toTimeoutHigh P.Cswitch
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hFscale : F ≤
      ((timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch + 1) /
        Real.log 3) * root := by
    have hnum : E + Real.log 2 ≤
        (timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch + 1) *
          root := by
      dsimp [E]
      nlinarith
    calc
      F = (E + Real.log 2) / Real.log 3 := rfl
      _ ≤ ((timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch + 1) *
          root) / Real.log 3 :=
        (div_le_div_iff_of_pos_right hlog3).2 hnum
      _ = ((timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch + 1) /
          Real.log 3) * root := by ring
  have hSscale : (shrinkingSwitchRank P.Cswitch M : ℝ) / 2 ≤
      timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch * root := by
    nlinarith
  have hFscale' : F ≤
      timeoutOddTrajectorySupportConstant P.run.toTimeoutHigh P.Cswitch *
        root := by
    simpa [timeoutOddTrajectorySupportConstant] using hFscale
  calc
    |(oddCount n j : ℝ) - (j : ℝ) / 2| ≤
        F + (shrinkingSwitchRank P.Cswitch M : ℝ) / 2 := hcompleted
    _ ≤ timeoutOddTrajectorySupportConstant P.run.toTimeoutHigh P.Cswitch *
          root + timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch *
            root := add_le_add hFscale' hSscale
    _ = timeoutCompletedOddTrajectorySupportConstant
          P.run.toTimeoutHigh P.Cswitch * root := by
      rw [timeoutCompletedOddTrajectorySupportConstant]
      ring
end FirstPassageLinearTransport
