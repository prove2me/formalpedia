-- Prove2me | solution 1 for FirstPassageLinearTransport.stageMap_rpow_one_add_eta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:14:51.062991+00:00
-- url     : https://prove2.me/submissions/c653f888-a7ab-4a23-97ba-cd0ea6c8c62a

import Definitions.hex_fb.hex_b8.Def_FirstPassageLinearTransport_NaturalDensityDescent
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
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
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_63.hex_09.Thm_FirstPassageLinearTransport_stageK_one_le
import Theorems.hex_a2.hex_47.Thm_FirstPassageLinearTransport_stageK_pos
import Theorems.hex_4b.hex_16.Thm_FirstPassageLinearTransport_stageMap_le_power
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
    {r eta : ℝ} (p : StageSetup r eta) {n : ℕ}
    (hn : 0 < n) (hnW : n ∈ extendedWindow p) :
    (stageMap p n : ℝ) ^ (1 + eta) ≤
      stageK p ^ 2 * (n : ℝ) ^ (1 + eta) := by
  have hstage := stageMap_le_power p hn hnW
  have hexp0 : 0 ≤ 1 + eta := by linarith [p.eta_pos]
  have hraise :
      (stageMap p n : ℝ) ^ (1 + eta) ≤
        (stageK p * (n : ℝ) ^ r) ^ (1 + eta) :=
    Real.rpow_le_rpow (by positivity) hstage hexp0
  have hKexp : stageK p ^ (1 + eta) ≤ stageK p ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (stageK_one_le p)
      (by linarith [p.eta_le_one])
  have hK : stageK p ^ (1 + eta) ≤ stageK p ^ 2 := by
    simpa [Real.rpow_two] using hKexp
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrexp : r * (1 + eta) ≤ 1 + eta := by
    nlinarith [p.r_lt_one.le, p.eta_pos]
  have hnPow : (n : ℝ) ^ (r * (1 + eta)) ≤
      (n : ℝ) ^ (1 + eta) :=
    Real.rpow_le_rpow_of_exponent_le hnOne hrexp
  calc
    (stageMap p n : ℝ) ^ (1 + eta) ≤
        (stageK p * (n : ℝ) ^ r) ^ (1 + eta) := hraise
    _ = stageK p ^ (1 + eta) *
        ((n : ℝ) ^ r) ^ (1 + eta) := by
      rw [Real.mul_rpow (stageK_pos p).le (by positivity)]
    _ = stageK p ^ (1 + eta) *
        (n : ℝ) ^ (r * (1 + eta)) := by
      rw [← Real.rpow_mul (by positivity)]
    _ ≤ stageK p ^ 2 * (n : ℝ) ^ (1 + eta) :=
      mul_le_mul hK hnPow (by positivity) (by positivity)
end FirstPassageLinearTransport
