-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_averageDirection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:59:41.055436+00:00
-- url     : https://prove2.me/submissions/eb9bd85c-904e-48b2-b9c2-23806a84c919

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_35.hex_96.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpPower_uniformSignedPoint
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 1 < p) (hT : 1 ≤ T)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) :
    lpNorm (conjugateExponent p) (averageDirection data) = data.Delta := by
  let q := conjugateExponent p
  have hq : 0 < q := lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp)
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hpower := lpPower_uniformSignedPoint data hq hsteps (1 / T)
  have habs : |(1 : ℝ) / T| = 1 / T := abs_of_pos (div_pos zero_lt_one hTreal)
  change O3.lpNorm q (uniformSignedPoint data (1 / T)) = data.Delta
  unfold O3.lpNorm
  rw [hpower, habs, hDelta]
  have honeDiv : (1 / (T : ℝ)) ^ q = (T : ℝ) ^ (-q) := by
    rw [show (1 / (T : ℝ)) = (T : ℝ) ^ (-1 : ℝ) by
      simp [div_eq_mul_inv, Real.rpow_neg_one]]
    rw [← Real.rpow_mul hTreal.le]
    congr 1
    ring
  rw [honeDiv]
  have hmul : (T : ℝ) * (T : ℝ) ^ (-q) = (T : ℝ) ^ (1 - q) := by
    calc
      (T : ℝ) * (T : ℝ) ^ (-q) =
          (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-q) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ ((1 : ℝ) + (-q)) := (Real.rpow_add hTreal 1 (-q)).symm
      _ = (T : ℝ) ^ (1 - q) := by congr 1 <;> ring
  rw [hmul, ← Real.rpow_mul hTreal.le]
  have hexp : (1 - q) * (1 / q) = -1 / p := by
    change (1 - p / (p - 1)) * (1 / (p / (p - 1))) = -1 / p
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1] <;> ring
  rw [hexp]
end V7.Stage5AboveTwoLowerS5A2Envelope
