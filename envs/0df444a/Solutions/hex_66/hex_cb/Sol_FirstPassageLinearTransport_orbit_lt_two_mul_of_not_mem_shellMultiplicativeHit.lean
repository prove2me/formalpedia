-- Prove2me | solution 1 for FirstPassageLinearTransport.orbit_lt_two_mul_of_not_mem_shellMultiplicativeHit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:17:45.315117+00:00
-- url     : https://prove2.me/submissions/550a6a4b-19f8-4682-8a2c-edf2e554dcd7

import Definitions.hex_fb.hex_b8.Def_FirstPassageLinearTransport_NaturalDensityDescent
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Theorems.hex_c9.hex_56.Thm_FirstPassageLinearTransport_multiplicative_prefix_le_of_not_crosses
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_f4.hex_b3.Thm_FirstPassageLinearTransport_orbit_scaled_lt_two_mul_parity
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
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
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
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
    {M n : ℕ} {u : ℝ}
    (hn : n ∈ dyadicShell M) (hnGood : n ∉ shellMultiplicativeHit M u)
    {j : ℕ} (hj : j ≤ M) :
    (orbit j n : ℝ) < 2 * u * n := by
  have hsafe :
      ¬crossesMultiplicativeFrom u M 1 (boolParityWord M n) := by
    simpa [shellMultiplicativeHit, hn] using hnGood
  have hmult := multiplicative_prefix_le_of_not_crosses
    (z := 1) (by norm_num) hsafe j hj
  have hscaled := orbit_scaled_lt_two_mul_parity hn hj
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have hscaledR :
      (2 : ℝ) ^ j * (orbit j n : ℝ) <
        2 * (3 : ℝ) ^ oddCount n j * (n : ℝ) := by
    exact_mod_cast hscaled
  have hFn :
      ((3 : ℝ) ^ oddCount n j / (2 : ℝ) ^ j) * (n : ℝ) ≤
        u * (n : ℝ) := by
    have hF : (3 : ℝ) ^ oddCount n j / (2 : ℝ) ^ j ≤ u := by
      simpa using hmult
    gcongr
  apply lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ j) _ hpow.le
  calc
    (2 : ℝ) ^ j * (orbit j n : ℝ) <
        2 * (3 : ℝ) ^ oddCount n j * (n : ℝ) := hscaledR
    _ = (2 : ℝ) ^ j *
        (2 * (((3 : ℝ) ^ oddCount n j / (2 : ℝ) ^ j) *
          (n : ℝ))) := by field_simp
    _ ≤ (2 : ℝ) ^ j * (2 * (u * (n : ℝ))) := by gcongr
    _ = (2 : ℝ) ^ j * (2 * u * n) := by ring
end FirstPassageLinearTransport
