-- Prove2me | solution 1 for FirstPassageLinearTransport.eventually_timeoutRun_completed_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:18:36.44644+00:00
-- url     : https://prove2.me/submissions/f94dcb57-bc2a-47b6-9621-7987c13b2328

import Definitions.hex_10.hex_90.Def_FirstPassageLinearTransport_TimeoutEndpointAsymptotics
import Definitions.hex_ce.hex_da.Def_FirstPassageLinearTransport_AsymptoticBounds
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Definitions.hex_16.hex_79.Def_FirstPassageLinearTransport_TimeoutOrbitCeiling
import Theorems.hex_6f.hex_e8.Thm_FirstPassageLinearTransport_eventually_timeoutRun_elapsed_centered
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
    (P : TimeoutHighRunData) {K₀ C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ M : ℕ in atTop, ∀ {L n elapsed q : ℕ},
      q ≤ shrinkingSwitchRank C M →
      TimeoutRecertificationRun P K₀ L M
        (shrinkingSwitchRank C M) n elapsed q →
      |driftGap * ((elapsed + (q - L) : ℕ) : ℝ) - (M : ℝ)| ≤
        2 * timeoutTimeSupportConstant P C *
          Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2)) := by
  have hElapsed := eventually_timeoutRun_elapsed_centered (K₀ := K₀) P hC
  have hPotential := eventually_timeoutTimePotential_source_le_sqrt P hC
  have hSwitch := eventually_shrinkingSwitchRank_lt_source hC
  filter_upwards [hElapsed, hPotential, hSwitch, eventually_ge_atTop (1 : ℕ)]
    with M hElapsed hPotential hSwitch hM
  intro L n elapsed q hqS hrun
  let S := shrinkingSwitchRank C M
  let sourcePotential := timeoutTimePotential P M S (M + 1)
  let root := Real.sqrt (((M : ℝ) + 2) * Real.log ((M : ℝ) + 2))
  have hElapsed' := hElapsed hqS hrun
  have hSsq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hS0)
      nlinarith [sq_nonneg ((S : ℝ) - 1)]
  have hreserve : (S : ℝ) ^ 2 ≤ sourcePotential := by
    dsimp [sourcePotential, S]
    exact timeout_switch_sq_le_source_potential P (by omega)
  have hvS : q - L ≤ S := (Nat.sub_le q L).trans hqS
  have hvR : ((q - L : ℕ) : ℝ) ≤ sourcePotential := by
    have hvSR : ((q - L : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hvS
    exact hvSR.trans (hSsq.trans hreserve)
  have hpot0 : 0 ≤ sourcePotential := by
    dsimp [sourcePotential, S]
    exact timeoutTimePotential_nonneg P M (shrinkingSwitchRank C M) (M + 1)
  have hgap_le_one : driftGap ≤ 1 := by
    linarith [driftGap_lt_a0, a0_lt_one]
  have hextra : driftGap * ((q - L : ℕ) : ℝ) ≤
      timeoutTimeSupportConstant P C * root := by
    have hgap0 : 0 ≤ driftGap := driftGap_pos.le
    have hfirst : driftGap * ((q - L : ℕ) : ℝ) ≤ sourcePotential := by
      calc
        driftGap * ((q - L : ℕ) : ℝ) ≤ 1 * ((q - L : ℕ) : ℝ) := by
          gcongr
        _ ≤ sourcePotential := by simpa using hvR
    have hscaled : sourcePotential ≤ 2 * sourcePotential / driftGap := by
      rw [le_div_iff₀ driftGap_pos]
      nlinarith
    calc
      driftGap * ((q - L : ℕ) : ℝ) ≤ sourcePotential := hfirst
      _ ≤ 1 + 2 * sourcePotential / driftGap := by linarith
      _ ≤ timeoutTimeSupportConstant P C * root := by
        simpa [sourcePotential, S, root, div_eq_mul_inv, mul_assoc] using hPotential
  calc
    |driftGap * ((elapsed + (q - L) : ℕ) : ℝ) - (M : ℝ)| =
        |(driftGap * (elapsed : ℝ) - (M : ℝ)) +
          driftGap * ((q - L : ℕ) : ℝ)| := by push_cast; ring
    _ ≤ |driftGap * (elapsed : ℝ) - (M : ℝ)| +
          |driftGap * ((q - L : ℕ) : ℝ)| := abs_add_le _ _
    _ = |driftGap * (elapsed : ℝ) - (M : ℝ)| +
          driftGap * ((q - L : ℕ) : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg driftGap_pos.le (Nat.cast_nonneg _))]
    _ ≤ timeoutTimeSupportConstant P C * root +
          timeoutTimeSupportConstant P C * root :=
      add_le_add hElapsed' hextra
    _ = 2 * timeoutTimeSupportConstant P C * root := by ring
end FirstPassageLinearTransport
