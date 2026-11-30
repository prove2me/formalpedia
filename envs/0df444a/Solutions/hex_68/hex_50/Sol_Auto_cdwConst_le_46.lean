-- Prove2me | solution 1 for Auto.cdwConst_le_46
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:30:30.182482+00:00
-- url     : https://prove2.me/submissions/6fb7ab33-d210-4493-b78d-160768794b22

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_9c.hex_b8.Thm_Auto_psiL1_le_seven_halves
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg


set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
namespace Auto
theorem _root_.solution : cdwConst ≤ 46 := by
  have hp := psiL1_le_seven_halves
  have hp0 := psiL1_nonneg
  have hs : Real.sqrt 14 ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14), Real.sqrt_nonneg 14]
  have hk : 0 ≤ 1 + 4 * psiL1 * Real.sqrt 14 := by positivity
  have hk' : 1 + 4 * psiL1 * Real.sqrt 14 ≤ 57 := by
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * psiL1)]
  have hbase : 1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 ≤ (46 : ℝ) ^ 4 := by
    nlinarith [sq_nonneg (57 - (1 + 4 * psiL1 * Real.sqrt 14))]
  have hroot := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have he : ((46 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 46 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 46)]
    norm_num
  rw [he] at hroot
  exact hroot
end Auto
