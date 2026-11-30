-- Prove2me | solution 1 for FirstPassageLinearTransport.timeoutOddThreshold_real_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:07:18.060353+00:00
-- url     : https://prove2.me/submissions/1a372d25-de2f-4be6-8077-787f66e44f1e

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_e9.hex_6f.Thm_FirstPassageLinearTransport_endpoint_probability_eq_logThreeTwo
import Theorems.hex_38.hex_38.Thm_FirstPassageLinearTransport_firstPassageEndpointDisplacement_pos
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution (q : ℕ) :
    (timeoutOddThreshold q : ℝ) ≤ (q : ℝ) * logThreeTwo := by
  have hp : 0 < logThreeTwo := by
    rw [← endpoint_probability_eq_logThreeTwo]
    linarith [firstPassageEndpointDisplacement_pos]
  by_cases hk0 : timeoutOddThreshold q = 0
  · rw [hk0]
    simpa using mul_nonneg (Nat.cast_nonneg q) hp.le
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hnot := Nat.find_min (exists_two_pow_lt_three_pow_succ q)
      (show k < timeoutOddThreshold q by omega)
    have hpowNat : 3 ^ timeoutOddThreshold q ≤ 2 ^ q := by
      rw [hk]
      omega
    have hpow :
        (3 : ℝ) ^ timeoutOddThreshold q ≤ (2 : ℝ) ^ q := by
      exact_mod_cast hpowNat
    have hlog := Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr
        (show (0 : ℝ) < (3 : ℝ) ^ timeoutOddThreshold q by positivity))
      (Set.mem_Ioi.mpr (show (0 : ℝ) < (2 : ℝ) ^ q by positivity)) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    unfold logThreeTwo
    rw [show (q : ℝ) * (Real.log 2 / Real.log 3) =
        ((q : ℝ) * Real.log 2) / Real.log 3 by ring]
    rw [le_div_iff₀ hlog3]
    simpa using hlog
end FirstPassageLinearTransport
