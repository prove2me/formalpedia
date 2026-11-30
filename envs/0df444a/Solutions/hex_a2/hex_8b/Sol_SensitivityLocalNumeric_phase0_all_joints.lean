-- Prove2me | solution 1 for SensitivityLocalNumeric.phase0_all_joints
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:21:15.116401+00:00
-- url     : https://prove2.me/submissions/7f8baf03-f4f0-40a4-a095-bd9654e2faf4

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_41.hex_9f.Def_Sensitivity214439_Phase0_Solutions_LocalNumericCertificatesCore
import Definitions.hex_0a.hex_5e.Def_Sensitivity214439_Phase0_Solutions_LocalNumericData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Mathlib.Tactic.IntervalCases
import Theorems.hex_3b.hex_e2.Thm_SensitivityLocalNumeric_phase0_jcert_5_5_10
import Theorems.hex_40.hex_aa.Thm_SensitivityLocalNumeric_phase0_jcert_5_5_11
import Theorems.hex_04.hex_1a.Thm_SensitivityLocalNumeric_phase0_jcert_5_6_7
import Theorems.hex_c4.hex_1d.Thm_SensitivityLocalNumeric_phase0_jcert_5_6_8
import Theorems.hex_1a.hex_64.Thm_SensitivityLocalNumeric_phase0_jcert_5_6_9
import Theorems.hex_a7.hex_6b.Thm_SensitivityLocalNumeric_phase0_jcert_5_6_10
import Theorems.hex_7b.hex_1a.Thm_SensitivityLocalNumeric_phase0_jcert_5_6_11
import Theorems.hex_e2.hex_c4.Thm_SensitivityLocalNumeric_phase0_jcert_5_7_8
import Theorems.hex_2d.hex_83.Thm_SensitivityLocalNumeric_phase0_jcert_5_8_10
import Theorems.hex_a6.hex_1f.Thm_SensitivityLocalNumeric_phase0_jcert_5_8_11
import Theorems.hex_10.hex_b6.Thm_SensitivityLocalNumeric_phase0_jcert_5_9_10
import Theorems.hex_96.hex_bc.Thm_SensitivityLocalNumeric_phase0_jcert_5_9_11
import Theorems.hex_f3.hex_02.Thm_SensitivityLocalNumeric_phase0_jcert_6_6_9
import Theorems.hex_53.hex_84.Thm_SensitivityLocalNumeric_phase0_jcert_6_6_10
import Theorems.hex_de.hex_59.Thm_SensitivityLocalNumeric_phase0_jcert_6_6_11
import Theorems.hex_f2.hex_2d.Thm_SensitivityLocalNumeric_phase0_jcert_6_7_8
import Theorems.hex_ab.hex_87.Thm_SensitivityLocalNumeric_phase0_jcert_6_7_9
open SensitivityLocalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem jc_5_5_6 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 5 6 (p0 5 6) (j0 5 5 6) := by decide +kernel
theorem jc_5_5_7 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 5 7 (p0 5 7) (j0 5 5 7) := by decide +kernel
theorem jc_5_5_8 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 5 8 (p0 5 8) (j0 5 5 8) := by decide +kernel
theorem jc_5_5_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 5 9 (p0 5 9) (j0 5 5 9) := by decide +kernel
theorem jc_5_7_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 7 9 (p0 7 9) (j0 5 7 9) := by decide +kernel
theorem jc_5_7_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 7 10 (p0 7 10) (j0 5 7 10) := by decide +kernel
theorem jc_5_7_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 7 11 (p0 7 11) (j0 5 7 11) := by decide +kernel
theorem jc_5_8_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 8 9 (p0 8 9) (j0 5 8 9) := by decide +kernel
theorem jc_5_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 10 11 (p0 10 11) (j0 5 10 11) := by decide +kernel
theorem jc_6_6_7 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 6 7 (p0 6 7) (j0 6 6 7) := by decide +kernel
theorem jc_6_6_8 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 6 8 (p0 6 8) (j0 6 6 8) := by decide +kernel
theorem jc_6_7_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 7 10 (p0 7 10) (j0 6 7 10) := by decide +kernel
theorem jc_6_7_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 7 11 (p0 7 11) (j0 6 7 11) := by decide +kernel
theorem jc_6_8_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 8 9 (p0 8 9) (j0 6 8 9) := by decide +kernel
theorem jc_6_8_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 8 10 (p0 8 10) (j0 6 8 10) := by decide +kernel
theorem jc_6_8_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 8 11 (p0 8 11) (j0 6 8 11) := by decide +kernel
theorem jc_6_9_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 9 10 (p0 9 10) (j0 6 9 10) := by decide +kernel
theorem jc_6_9_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 9 11 (p0 9 11) (j0 6 9 11) := by decide +kernel
theorem jc_6_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 10 11 (p0 10 11) (j0 6 10 11) := by decide +kernel
theorem jc_7_7_8 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 7 8 (p0 7 8) (j0 7 7 8) := by decide +kernel
theorem jc_7_7_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 7 9 (p0 7 9) (j0 7 7 9) := by decide +kernel
theorem jc_7_7_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 7 10 (p0 7 10) (j0 7 7 10) := by decide +kernel
theorem jc_7_7_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 7 11 (p0 7 11) (j0 7 7 11) := by decide +kernel
theorem jc_7_8_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 8 9 (p0 8 9) (j0 7 8 9) := by decide +kernel
theorem jc_7_8_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 8 10 (p0 8 10) (j0 7 8 10) := by decide +kernel
theorem jc_7_8_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 8 11 (p0 8 11) (j0 7 8 11) := by decide +kernel
theorem jc_7_9_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 9 10 (p0 9 10) (j0 7 9 10) := by decide +kernel
theorem jc_7_9_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 9 11 (p0 9 11) (j0 7 9 11) := by decide +kernel
theorem jc_7_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 7 10 11 (p0 10 11) (j0 7 10 11) := by decide +kernel
theorem jc_8_8_9 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 8 9 (p0 8 9) (j0 8 8 9) := by decide +kernel
theorem jc_8_8_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 8 10 (p0 8 10) (j0 8 8 10) := by decide +kernel
theorem jc_8_8_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 8 11 (p0 8 11) (j0 8 8 11) := by decide +kernel
theorem jc_8_9_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 9 10 (p0 9 10) (j0 8 9 10) := by decide +kernel
theorem jc_8_9_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 9 11 (p0 9 11) (j0 8 9 11) := by decide +kernel
theorem jc_8_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 8 10 11 (p0 10 11) (j0 8 10 11) := by decide +kernel
theorem jc_9_9_10 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 9 9 10 (p0 9 10) (j0 9 9 10) := by decide +kernel
theorem jc_9_9_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 9 9 11 (p0 9 11) (j0 9 9 11) := by decide +kernel
theorem jc_9_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 9 10 11 (p0 10 11) (j0 9 10 11) := by decide +kernel
theorem jc_10_10_11 : JointCertified phase0 input0 SensitivityLiteralRay.image0Data 10 10 11 (p0 10 11) (j0 10 10 11) := by decide +kernel

theorem solution : ∀ c x n : Fin 12, 5 ≤ c.val → c ≤ x → x < n →
    JointCertified phase0 input0 SensitivityLiteralRay.image0Data
      c x n (p0 x.val n.val) (j0 c.val x.val n.val) := by
  rintro ⟨c, hc⟩ ⟨x, hx⟩ ⟨n, hn⟩ h5 hcx hxn
  simp only [Fin.mk_le_mk, Fin.mk_lt_mk] at hcx hxn h5
  interval_cases c <;> (try omega) <;> interval_cases x <;> (try omega) <;> interval_cases n <;> (try omega)
  · exact jc_5_5_6
  · exact jc_5_5_7
  · exact jc_5_5_8
  · exact jc_5_5_9
  · exact phase0_jcert_5_5_10
  · exact phase0_jcert_5_5_11
  · exact phase0_jcert_5_6_7
  · exact phase0_jcert_5_6_8
  · exact phase0_jcert_5_6_9
  · exact phase0_jcert_5_6_10
  · exact phase0_jcert_5_6_11
  · exact phase0_jcert_5_7_8
  · exact jc_5_7_9
  · exact jc_5_7_10
  · exact jc_5_7_11
  · exact jc_5_8_9
  · exact phase0_jcert_5_8_10
  · exact phase0_jcert_5_8_11
  · exact phase0_jcert_5_9_10
  · exact phase0_jcert_5_9_11
  · exact jc_5_10_11
  · exact jc_6_6_7
  · exact jc_6_6_8
  · exact phase0_jcert_6_6_9
  · exact phase0_jcert_6_6_10
  · exact phase0_jcert_6_6_11
  · exact phase0_jcert_6_7_8
  · exact phase0_jcert_6_7_9
  · exact jc_6_7_10
  · exact jc_6_7_11
  · exact jc_6_8_9
  · exact jc_6_8_10
  · exact jc_6_8_11
  · exact jc_6_9_10
  · exact jc_6_9_11
  · exact jc_6_10_11
  · exact jc_7_7_8
  · exact jc_7_7_9
  · exact jc_7_7_10
  · exact jc_7_7_11
  · exact jc_7_8_9
  · exact jc_7_8_10
  · exact jc_7_8_11
  · exact jc_7_9_10
  · exact jc_7_9_11
  · exact jc_7_10_11
  · exact jc_8_8_9
  · exact jc_8_8_10
  · exact jc_8_8_11
  · exact jc_8_9_10
  · exact jc_8_9_11
  · exact jc_8_10_11
  · exact jc_9_9_10
  · exact jc_9_9_11
  · exact jc_9_10_11
  · exact jc_10_10_11
