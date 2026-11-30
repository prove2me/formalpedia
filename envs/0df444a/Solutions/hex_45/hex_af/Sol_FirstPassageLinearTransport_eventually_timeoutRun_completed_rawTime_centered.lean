-- Prove2me | solution 1 for FirstPassageLinearTransport.eventually_timeoutRun_completed_rawTime_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:22:39.075871+00:00
-- url     : https://prove2.me/submissions/2a97fa16-a117-46f7-8a6c-b7623c3213e2

import Definitions.hex_16.hex_79.Def_FirstPassageLinearTransport_TimeoutOrbitCeiling
import Definitions.hex_94.hex_c8.Def_FirstPassageLinearTransport_TimeoutRawClock
import Theorems.hex_c7.hex_b1.Thm_FirstPassageLinearTransport_rawTime_add_exact_halving
import Theorems.hex_ef.hex_9e.Thm_FirstPassageLinearTransport_eventually_timeoutRun_rawTime_centered
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_cc.hex_40.Thm_FirstPassageLinearTransport_a0_lt_one
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_55.hex_c7.Thm_FirstPassageLinearTransport_driftGap_lt_a0
import Theorems.hex_4b.hex_74.Thm_FirstPassageLinearTransport_driftGap_pos
import Theorems.hex_c5.hex_10.Thm_FirstPassageLinearTransport_eventually_shrinkingSwitchRank_lt_source
import Theorems.hex_a4.hex_6a.Thm_FirstPassageLinearTransport_eventually_timeoutTimePotential_source_le_sqrt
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
import Theorems.hex_4c.hex_a9.Thm_FirstPassageLinearTransport_timeoutTimePotential_nonneg
import Theorems.hex_b0.hex_26.Thm_FirstPassageLinearTransport_timeout_switch_sq_le_source_potential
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
    ∀ᶠ M : ℕ in atTop, ∀ {L n elapsed q : ℕ},
      L = movingTerminalRank A M →
      q ≤ shrinkingSwitchRank P.Cswitch M →
      TimeoutRecertificationRun P.run.toTimeoutHigh P.K₀ L M
        (shrinkingSwitchRank P.Cswitch M) n elapsed q →
      orbit elapsed n = 2 ^ q →
      |(2 * driftGap / 3) *
          (rawTime n (elapsed + (q - L)) : ℝ) - (M : ℝ)| ≤
        timeoutCompletedRawClockSupportConstant P.run.toTimeoutHigh P.Cswitch *
          Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2)) := by
  have hRaw := eventually_timeoutRun_rawTime_centered P hbuffer
  have hPotential := eventually_timeoutTimePotential_source_le_sqrt
    P.run.toTimeoutHigh P.Cswitch_pos.le
  have hSwitch := eventually_shrinkingSwitchRank_lt_source P.Cswitch_pos.le
  filter_upwards [hRaw, hPotential, hSwitch, eventually_ge_atTop (1 : ℕ)]
    with M hRaw hPotential hSwitch hM
  intro L n elapsed q hL hqS hrun heq
  let S := shrinkingSwitchRank P.Cswitch M
  let sourcePotential := timeoutTimePotential P.run.toTimeoutHigh M S (M + 1)
  let root := Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2))
  have hrun' : TimeoutRecertificationRun P.run.toTimeoutHigh P.K₀
      (movingTerminalRank A M) M (shrinkingSwitchRank P.Cswitch M)
      n elapsed q := by
    simpa [hL] using hrun
  have hRaw' := hRaw hqS hrun'
  have hvq : q - L ≤ q := Nat.sub_le q L
  have htime : rawTime n (elapsed + (q - L)) =
      rawTime n elapsed + (q - L) :=
    rawTime_add_exact_halving heq hvq
  have hSsq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hS0)
      nlinarith [sq_nonneg ((S : ℝ) - 1)]
  have hreserve : (S : ℝ) ^ 2 ≤ sourcePotential := by
    dsimp [sourcePotential, S]
    exact timeout_switch_sq_le_source_potential P.run.toTimeoutHigh (by omega)
  have hvS : q - L ≤ S := (Nat.sub_le q L).trans hqS
  have hvR : ((q - L : ℕ) : ℝ) ≤ sourcePotential := by
    have hvSR : ((q - L : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hvS
    exact hvSR.trans (hSsq.trans hreserve)
  have hcoef0 : 0 ≤ 2 * driftGap / 3 :=
    div_nonneg (mul_nonneg (by norm_num) driftGap_pos.le) (by norm_num)
  have hcoefGap : 2 * driftGap / 3 ≤ driftGap := by
    nlinarith [driftGap_pos]
  have hextra : (2 * driftGap / 3) * ((q - L : ℕ) : ℝ) ≤
      timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch * root := by
    have hfirst : (2 * driftGap / 3) * ((q - L : ℕ) : ℝ) ≤
        sourcePotential := by
      calc
        (2 * driftGap / 3) * ((q - L : ℕ) : ℝ) ≤
            driftGap * ((q - L : ℕ) : ℝ) := by gcongr
        _ ≤ 1 * ((q - L : ℕ) : ℝ) := by
          have hgap_le_one : driftGap ≤ 1 := by
            linarith [driftGap_lt_a0, a0_lt_one]
          gcongr
        _ ≤ sourcePotential := by simpa using hvR
    have hpot0 : 0 ≤ sourcePotential := by
      dsimp [sourcePotential, S]
      exact timeoutTimePotential_nonneg P.run.toTimeoutHigh M
        (shrinkingSwitchRank P.Cswitch M) (M + 1)
    have hscaled : sourcePotential ≤ 2 * sourcePotential / driftGap := by
      rw [le_div_iff₀ driftGap_pos]
      have hgap_le_one : driftGap ≤ 1 := by
        linarith [driftGap_lt_a0, a0_lt_one]
      nlinarith
    calc
      (2 * driftGap / 3) * ((q - L : ℕ) : ℝ) ≤ sourcePotential := hfirst
      _ ≤ 1 + 2 * sourcePotential / driftGap := by linarith
      _ ≤ timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch * root := by
        simpa [sourcePotential, S, root, div_eq_mul_inv, mul_assoc] using hPotential
  calc
    |(2 * driftGap / 3) *
          (rawTime n (elapsed + (q - L)) : ℝ) - (M : ℝ)| =
        |((2 * driftGap / 3) * (rawTime n elapsed : ℝ) - (M : ℝ)) +
          (2 * driftGap / 3) * ((q - L : ℕ) : ℝ)| := by
      rw [htime]
      push_cast
      ring
    _ ≤ |(2 * driftGap / 3) * (rawTime n elapsed : ℝ) - (M : ℝ)| +
          |(2 * driftGap / 3) * ((q - L : ℕ) : ℝ)| := abs_add_le _ _
    _ = |(2 * driftGap / 3) * (rawTime n elapsed : ℝ) - (M : ℝ)| +
          (2 * driftGap / 3) * ((q - L : ℕ) : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hcoef0 (Nat.cast_nonneg _))]
    _ ≤ timeoutRawClockSupportConstant P.run.toTimeoutHigh P.Cswitch * root +
          timeoutTimeSupportConstant P.run.toTimeoutHigh P.Cswitch * root :=
      add_le_add hRaw' hextra
    _ = timeoutCompletedRawClockSupportConstant P.run.toTimeoutHigh P.Cswitch *
          root := by
      unfold timeoutCompletedRawClockSupportConstant
      ring
end FirstPassageLinearTransport
