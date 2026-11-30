-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:49:50.564213+00:00
-- url     : https://prove2.me/submissions/0194c71f-d9ee-4042-91b6-4e981de38107

import Definitions.hex_c1.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_all
import Theorems.hex_13.hex_54.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w0
import Theorems.hex_45.hex_4b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w1
import Theorems.hex_06.hex_7e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w2
import Theorems.hex_4a.hex_3d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w3
import Theorems.hex_8c.hex_bf.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w4
import Theorems.hex_46.hex_24.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w5
import Theorems.hex_69.hex_36.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w6
import Theorems.hex_da.hex_0d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w7
import Theorems.hex_79.hex_77.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w8
import Theorems.hex_89.hex_11.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w9
import Theorems.hex_83.hex_a0.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w10
import Theorems.hex_81.hex_de.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w11
import Theorems.hex_19.hex_8e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w12
import Theorems.hex_6d.hex_a0.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w13
import Theorems.hex_0d.hex_e8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w14
import Theorems.hex_67.hex_82.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w15
import Theorems.hex_29.hex_0a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w16
import Theorems.hex_12.hex_42.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w17
import Theorems.hex_cf.hex_9a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w18
import Theorems.hex_f6.hex_88.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I11_w19

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM4F9I11All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM4F9I11All, h, certOK_m4F9I11_w0, certOK_m4F9I11_w1, certOK_m4F9I11_w2, certOK_m4F9I11_w3, certOK_m4F9I11_w4, certOK_m4F9I11_w5, certOK_m4F9I11_w6, certOK_m4F9I11_w7, certOK_m4F9I11_w8, certOK_m4F9I11_w9, certOK_m4F9I11_w10, certOK_m4F9I11_w11, certOK_m4F9I11_w12, certOK_m4F9I11_w13, certOK_m4F9I11_w14, certOK_m4F9I11_w15, certOK_m4F9I11_w16, certOK_m4F9I11_w17, certOK_m4F9I11_w18, certOK_m4F9I11_w19, Bool.and_self]
