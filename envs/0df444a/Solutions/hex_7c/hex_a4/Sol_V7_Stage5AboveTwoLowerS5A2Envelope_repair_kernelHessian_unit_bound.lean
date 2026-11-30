-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelHessian_unit_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:51.25075+00:00
-- url     : https://prove2.me/submissions/2808a1a8-ae7d-41ed-88dc-be7ae06d345e

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Theorems.hex_be.hex_da.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_kernelR0_le_exp_mul_lpNorm
import Theorems.hex_90.hex_e8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_logarithmic_hessian_scalar_bound
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_c0.hex_1d.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelHessian_quadratic_bound
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_a6.hex_6e.Thm_V7_Stage5AboveTwoLower_S5ARepair_repair_hessian_coefficient_lt_101_div_25_mul_r0
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (z e : Point d)
    (hz : lpNorm p z ≤ 1) :
    O3.pairing e
        (kernelHessian (kernelR0 p d) (repairTheta p d) z e) ≤
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d) *
        lpNorm p e ^ (2 : ℕ) := by
  let r := kernelR0 p d
  let theta := repairTheta p d
  have hr : 2 < r := two_lt_kernelR0 hp hd
  have htheta : 1 < theta := one_lt_repairTheta hp hd
  have htr : 2 * theta < r := two_mul_repairTheta_lt_kernelR0 hp hd
  have hraw := kernelHessian_quadratic_bound hr htheta htr z e
  change O3.pairing e (kernelHessian r theta z e) ≤
    (if p ≤ 3 * Real.log d then 5 * p
     else 15 * Real.exp (2 / 3) * Real.log d) *
      lpNorm p e ^ (2 : ℕ)
  by_cases hregime : p ≤ 3 * Real.log d
  · rw [if_pos hregime]
    have hrp : r = p := by simp [r, kernelR0, min_eq_left hregime]
    have ha : 0 ≤ 2 * theta - 2 := by linarith
    have hzpow : lpNorm r z ^ (2 * theta - 2) ≤ 1 := by
      rw [hrp]
      exact Real.rpow_le_one (O3.lpNorm_nonneg p z) hz ha
    have hcoeff : 4 * theta * (r - 1) ≤ 5 * p := by
      have hc := repair_hessian_coefficient_lt_101_div_25_mul_r0 hp hd
      dsimp [r, theta]
      rw [kernelR0, min_eq_left hregime] at hc ⊢
      nlinarith
    rw [hrp] at hraw hzpow ⊢
    have hcoeffp : 4 * theta * (p - 1) ≤ 5 * p := by
      simpa [hrp] using hcoeff
    have hcoefNonneg : 0 ≤ 4 * theta * (p - 1) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have heNonneg : 0 ≤ lpNorm p e ^ (2 : ℕ) := sq_nonneg _
    calc
      O3.pairing e (kernelHessian p theta z e) ≤
          4 * theta * (p - 1) * lpNorm p z ^ (2 * theta - 2) *
            lpNorm p e ^ (2 : ℕ) := hraw
      _ ≤ (4 * theta * (p - 1)) * 1 * lpNorm p e ^ (2 : ℕ) := by
        gcongr
      _ = (4 * theta * (p - 1)) * lpNorm p e ^ (2 : ℕ) := by ring
      _ ≤ 5 * p * lpNorm p e ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hcoeffp heNonneg
  · rw [if_neg hregime]
    let K : ℝ := Real.exp (1 / 3)
    have hKpos : 0 < K := Real.exp_pos _
    have hzconv := lpNorm_kernelR0_le_exp_mul_lpNorm hp hd hregime z
    have heconv := lpNorm_kernelR0_le_exp_mul_lpNorm hp hd hregime e
    change lpNorm r z ≤ K * lpNorm p z at hzconv
    change lpNorm r e ≤ K * lpNorm p e at heconv
    have hzK : lpNorm r z ≤ K := by
      calc
        lpNorm r z ≤ K * lpNorm p z := hzconv
        _ ≤ K * 1 := by gcongr
        _ = K := mul_one K
    have ha : 0 ≤ 2 * theta - 2 := by linarith
    have hzpow : lpNorm r z ^ (2 * theta - 2) ≤
        Real.exp ((2 * theta - 2) / 3) := by
      calc
        lpNorm r z ^ (2 * theta - 2) ≤ K ^ (2 * theta - 2) :=
          Real.rpow_le_rpow (O3.lpNorm_nonneg r z) hzK ha
        _ = Real.exp ((2 * theta - 2) / 3) := by
          dsimp [K]
          rw [← Real.exp_mul]
          congr 1
          ring
    have hesq : lpNorm r e ^ (2 : ℕ) ≤
        (K * lpNorm p e) ^ (2 : ℕ) := by
      nlinarith [O3.lpNorm_nonneg r e, O3.lpNorm_nonneg p e]
    have hcoefNonneg : 0 ≤ 4 * theta * (r - 1) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hzpNonneg : 0 ≤ lpNorm r z ^ (2 * theta - 2) :=
      Real.rpow_nonneg (O3.lpNorm_nonneg r z) _
    have htarget := repair_logarithmic_hessian_scalar_bound hp hd hregime
    change 4 * theta * (r - 1) * Real.exp (2 * theta / 3) ≤
      15 * Real.exp (2 / 3) * Real.log d at htarget
    calc
      O3.pairing e (kernelHessian r theta z e) ≤
          4 * theta * (r - 1) * lpNorm r z ^ (2 * theta - 2) *
            lpNorm r e ^ (2 : ℕ) := hraw
      _ ≤ 4 * theta * (r - 1) *
          Real.exp ((2 * theta - 2) / 3) *
            (K * lpNorm p e) ^ (2 : ℕ) := by
        gcongr
      _ = (4 * theta * (r - 1) * Real.exp (2 * theta / 3)) *
          lpNorm p e ^ (2 : ℕ) := by
        dsimp [K]
        rw [mul_pow]
        rw [show (Real.exp (1 / 3)) ^ (2 : ℕ) = Real.exp (2 / 3) by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        have hexpid : Real.exp ((2 * theta - 2) / 3) * Real.exp (2 / 3) =
            Real.exp (2 * theta / 3) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          4 * theta * (r - 1) * Real.exp ((2 * theta - 2) / 3) *
              (Real.exp (2 / 3) * lpNorm p e ^ (2 : ℕ)) =
              (4 * theta * (r - 1)) *
                (Real.exp ((2 * theta - 2) / 3) * Real.exp (2 / 3)) *
                  lpNorm p e ^ (2 : ℕ) := by ring
          _ = (4 * theta * (r - 1) * Real.exp (2 * theta / 3)) *
                lpNorm p e ^ (2 : ℕ) := by rw [hexpid]
      _ ≤ (15 * Real.exp (2 / 3) * Real.log d) *
          lpNorm p e ^ (2 : ℕ) := by
        gcongr
end V7.Stage5AboveTwoLowerS5A2Envelope
