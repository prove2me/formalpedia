-- Prove2me | solution 1 for GlobalTheory.PairLift.FromSigned.gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:23.429854+00:00
-- url     : https://prove2.me/submissions/b3629af2-0d4d-423c-8d5b-a466fed27266

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
theorem _root_.solution {n m N : ℕ} (hm : 2 * m ≤ n) (hn : n ≤ N) (hN : 1800 < N) :
    120 * (n : ℝ) * ((m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (N : ℝ) ^ 3 := by
  set y : ℝ := ((m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) with hy0
  have y0 : 0 ≤ y := by positivity
  have hy : y ^ 2 = (m : ℝ) ^ 3 := by
    rw [hy0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hM : (1800 : ℝ) < N := by exact_mod_cast hN
  have hmM : 2 * (m : ℝ) ≤ N := by exact_mod_cast hm.trans hn
  have hnM : (n : ℝ) ≤ N := by exact_mod_cast hn
  have m0 : (0 : ℝ) ≤ m := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have h3 : (2 * (m : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmM 3
  have h2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ n0 hnM 2
  have hsq : (60 * (n : ℝ) * y) ^ 2 ≤ ((N : ℝ) ^ 3) ^ 2 := by
    have e : (60 * (n : ℝ) * y) ^ 2 = 450 * (n : ℝ) ^ 2 * (2 * (m : ℝ)) ^ 3 := by
      rw [mul_pow, hy]; ring
    rw [e]
    have N0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have a1 : 450 * (n : ℝ) ^ 2 * (2 * (m : ℝ)) ^ 3 ≤ 450 * (N : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by positivity) (by positivity)
    have a2 : 450 * (N : ℝ) ^ 2 * (N : ℝ) ^ 3 ≤ ((N : ℝ) ^ 3) ^ 2 := by
      have : 450 * (N : ℝ) ^ 2 * (N : ℝ) ^ 3 = 450 * (N : ℝ) ^ 5 := by ring
      rw [this]
      have : ((N : ℝ) ^ 3) ^ 2 = (N : ℝ) * (N : ℝ) ^ 5 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hle : 60 * (n : ℝ) * y ≤ (N : ℝ) ^ 3 := by
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  linarith
end GlobalTheory.PairLift.FromSigned
