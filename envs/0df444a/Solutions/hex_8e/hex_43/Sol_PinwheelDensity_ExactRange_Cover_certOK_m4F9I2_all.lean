-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:14.245605+00:00
-- url     : https://prove2.me/submissions/4df3eebe-c1cc-4f45-90d2-bda257d70476

import Definitions.hex_b5.hex_f8.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_all
import Theorems.hex_cf.hex_c7.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w0
import Theorems.hex_8f.hex_51.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w1
import Theorems.hex_ab.hex_e1.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w2
import Theorems.hex_b9.hex_08.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w3
import Theorems.hex_14.hex_aa.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w4
import Theorems.hex_65.hex_29.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w5
import Theorems.hex_b4.hex_8e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w6
import Theorems.hex_2c.hex_ac.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w7
import Theorems.hex_7d.hex_11.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w8
import Theorems.hex_69.hex_46.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w9
import Theorems.hex_d5.hex_33.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w10
import Theorems.hex_1e.hex_5e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I2_w11

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM4F9I2All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM4F9I2All, h, certOK_m4F9I2_w0, certOK_m4F9I2_w1, certOK_m4F9I2_w2, certOK_m4F9I2_w3, certOK_m4F9I2_w4, certOK_m4F9I2_w5, certOK_m4F9I2_w6, certOK_m4F9I2_w7, certOK_m4F9I2_w8, certOK_m4F9I2_w9, certOK_m4F9I2_w10, certOK_m4F9I2_w11, Bool.and_self]
