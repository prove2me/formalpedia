-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repair_logarithmic_hessian_scalar_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:47:35.318118+00:00
-- url     : https://prove2.me/submissions/6eeba865-87f6-4166-afcf-6a525bcb6312

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_a7.hex_a4.Thm_V7_Stage5AboveTwoLower_S5ARepair_repairTheta_lt_101_div_100
import Theorems.hex_a6.hex_6e.Thm_V7_Stage5AboveTwoLower_S5ARepair_repair_hessian_coefficient_lt_101_div_25_mul_r0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (hregime : ¬ p ≤ 3 * Real.log d) :
    4 * repairTheta p d * (kernelR0 p d - 1) *
        Real.exp (2 * repairTheta p d / 3) ≤
      15 * Real.exp (2 / 3) * Real.log d := by
  have hr : kernelR0 p d = 3 * Real.log d := by
    rw [kernelR0, min_eq_right (le_of_not_ge hregime)]
  have hlog : 0 < Real.log d := by
    exact Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : 1 < 2) hd))
  have hcoeff := repair_hessian_coefficient_lt_101_div_25_mul_r0 hp hd
  rw [hr] at hcoeff
  have htheta := repairTheta_lt_101_div_100 hp hd
  have hexparg : 2 * repairTheta p d / 3 ≤ 101 / 150 := by
    linarith
  have hexp : Real.exp (2 * repairTheta p d / 3) ≤
      Real.exp (2 / 3) * (150 / 149) := by
    calc
      Real.exp (2 * repairTheta p d / 3) ≤ Real.exp (101 / 150) :=
        Real.exp_le_exp.mpr hexparg
      _ = Real.exp (2 / 3) * Real.exp (1 / 150) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (2 / 3) * (150 / 149) := by
        gcongr
        have hs := Real.exp_bound_div_one_sub_of_interval
          (x := (1 / 150 : ℝ)) (by norm_num) (by norm_num)
        norm_num at hs ⊢
        exact hs
  have hcoeffNonneg : 0 ≤
      4 * repairTheta p d * (kernelR0 p d - 1) := by
    have ht := one_lt_repairTheta hp hd
    have hrpos := two_lt_kernelR0 hp hd
    nlinarith [mul_pos (by positivity : 0 < 4 * repairTheta p d)
      (by linarith : 0 < kernelR0 p d - 1)]
  have hmul := mul_le_mul hcoeff.le hexp (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hlog.le))
  rw [hr]
  nlinarith [Real.exp_pos (2 / 3)]
end V7.Stage5AboveTwoLowerS5A2Envelope
