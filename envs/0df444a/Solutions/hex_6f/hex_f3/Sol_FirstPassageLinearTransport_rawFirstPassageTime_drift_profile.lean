-- Prove2me | solution 1 for FirstPassageLinearTransport.rawFirstPassageTime_drift_profile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:26:00.345679+00:00
-- url     : https://prove2.me/submissions/7267f972-009e-4aeb-b3e7-4cd3b16ed8cd

import Definitions.hex_94.hex_c8.Def_FirstPassageLinearTransport_TimeoutRawClock
import Definitions.hex_8c.hex_30.Def_FirstPassageLinearTransport_TimeoutTrajectoryProfile
import Theorems.hex_53.hex_08.Thm_FirstPassageLinearTransport_rawTime_strictMono
import Theorems.hex_ff.hex_74.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_le
import Theorems.hex_87.hex_5b.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_self
import Theorems.hex_8a.hex_4f.Thm_FirstPassageLinearTransport_rawFirstPassageTime_self
import Theorems.hex_8d.hex_37.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_landingBand
import Theorems.hex_b6.hex_08.Thm_FirstPassageLinearTransport_rawFirstPassageTime_eq_rawTime_shortcutFirstPassageTime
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
import Theorems.hex_e7.hex_47.Thm_FirstPassageLinearTransport_orbit_pos
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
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
    {n k : ℕ} {z E : ℝ}
    (hn : 0 < n) (hzStart : z < (n : ℝ))
    (hk : (orbit k n : ℝ) ≤ z)
    (htube : ∀ i : ℕ, i ≤ rawTime n k → |rawLogDeviation n i| ≤ E) :
    |(2 * driftGap / 3) * (rawFirstPassageTime n z : ℝ) * Real.log 2 -
        Real.log ((n : ℝ) / z)| ≤ E + Real.log 2 := by
  let tau := shortcutFirstPassageTime n z
  let ell := rawFirstPassageTime n z
  have hidentity :=
    rawFirstPassageTime_eq_rawTime_shortcutFirstPassageTime hn hzStart hk
  have hellEq : ell = rawTime n tau := by simpa [ell, tau] using hidentity.1
  have htauLe0 := shortcutFirstPassageTime_le hk
  have htauLe : tau ≤ k := by simpa [tau] using htauLe0
  have hellLe : ell ≤ rawTime n k := by
    rw [hellEq]
    exact (rawTime_strictMono n).monotone htauLe
  have hband0 := shortcutFirstPassageTime_landingBand hzStart hk
  have hband : z < 2 * (rawOrbit ell n : ℝ) ∧
      (rawOrbit ell n : ℝ) ≤ z := by
    have hlandingEq : rawOrbit ell n = orbit tau n := by
      simpa [ell, tau] using hidentity.2
    simpa [hlandingEq, tau] using hband0
  have hlandNat : 0 < rawOrbit ell n := by
    have horbitPos := orbit_pos hn tau
    have hlandingEq : rawOrbit ell n = orbit tau n := by
      simpa [ell, tau] using hidentity.2
    simpa [hlandingEq] using horbitPos
  have hland : (0 : ℝ) < rawOrbit ell n := by exact_mod_cast hlandNat
  have hz : 0 < z := hland.trans_le hband.2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogUpper := Real.log_le_log hland hband.2
  have hlogLower := Real.strictMonoOn_log
    (Set.mem_Ioi.mpr hz)
    (Set.mem_Ioi.mpr (mul_pos (by norm_num) hland)) hband.1
  rw [Real.log_mul (by norm_num)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlandNat))] at hlogLower
  have hdev := htube ell hellLe
  rw [rawLogDeviation] at hdev
  rw [Real.log_div hnR.ne' hz.ne', abs_le]
  have hdevBounds := abs_le.mp hdev
  constructor <;> nlinarith
end FirstPassageLinearTransport
