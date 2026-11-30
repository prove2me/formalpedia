-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K8.checks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:56:22.030844+00:00
-- url     : https://prove2.me/submissions/42c29acd-7e35-4519-85cd-cda1b9d954e6

import Mathlib
import Definitions.hex_8e.hex_8e.Def_OAIQ024S013
import Definitions.hex_44.hex_81.Def_OAIQ024S014
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016
import Theorems.hex_9d.hex_97.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_12
import Theorems.hex_f2.hex_5a.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_13
import Theorems.hex_50.hex_6d.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_14
import Theorems.hex_26.hex_5e.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_15
import Theorems.hex_81.hex_d4.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_16
import Theorems.hex_12.hex_49.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_17
import Theorems.hex_a4.hex_7c.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_18
import Theorems.hex_13.hex_79.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_19
import Theorems.hex_d9.hex_a9.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_20
import Theorems.hex_4f.hex_a3.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_21
import Theorems.hex_60.hex_e5.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_22
import Theorems.hex_13.hex_41.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_23
import Theorems.hex_f3.hex_8c.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_24
import Theorems.hex_08.hex_19.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_25
import Theorems.hex_7b.hex_12.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_26
import Theorems.hex_cf.hex_b7.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_27
import Theorems.hex_e8.hex_37.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_28
import Theorems.hex_70.hex_ba.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_29
import Theorems.hex_54.hex_68.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_30
import Theorems.hex_c1.hex_81.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_31
import Theorems.hex_8e.hex_29.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_32
import Theorems.hex_9d.hex_d8.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_33
import Theorems.hex_b3.hex_6c.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_34
import Theorems.hex_1e.hex_f9.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_35
import Theorems.hex_9c.hex_9f.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_36
import Theorems.hex_1c.hex_47.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_37
import Theorems.hex_1e.hex_b9.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_38
import Theorems.hex_9f.hex_e7.Thm_OAI_SKRatio_Certificate_Data_J4K8_check_39

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K8

lemma check_0 : expression.check (-10+(0:ℚ)*(10*(1/20))) (1/20) 10 (blocks 0) = true := by decide +kernel
lemma check_1 : expression.check (-10+(1:ℚ)*(10*(1/20))) (1/20) 10 (blocks 1) = true := by decide +kernel
lemma check_2 : expression.check (-10+(2:ℚ)*(10*(1/20))) (1/20) 10 (blocks 2) = true := by decide +kernel
lemma check_3 : expression.check (-10+(3:ℚ)*(10*(1/20))) (1/20) 10 (blocks 3) = true := by decide +kernel
lemma check_4 : expression.check (-10+(4:ℚ)*(10*(1/20))) (1/20) 10 (blocks 4) = true := by decide +kernel
lemma check_5 : expression.check (-10+(5:ℚ)*(10*(1/20))) (1/20) 10 (blocks 5) = true := by decide +kernel
lemma check_6 : expression.check (-10+(6:ℚ)*(10*(1/20))) (1/20) 10 (blocks 6) = true := by decide +kernel
lemma check_7 : expression.check (-10+(7:ℚ)*(10*(1/20))) (1/20) 10 (blocks 7) = true := by decide +kernel
lemma check_8 : expression.check (-10+(8:ℚ)*(10*(1/20))) (1/20) 10 (blocks 8) = true := by decide +kernel
lemma check_9 : expression.check (-10+(9:ℚ)*(10*(1/20))) (1/20) 10 (blocks 9) = true := by decide +kernel
lemma check_10 : expression.check (-10+(10:ℚ)*(10*(1/20))) (1/20) 10 (blocks 10) = true := by decide +kernel
lemma check_11 : expression.check (-10+(11:ℚ)*(10*(1/20))) (1/20) 10 (blocks 11) = true := by decide +kernel

lemma checks_oai (i : ℕ) (hi : i < 40) :
    expression.check (-10+(i:ℚ)*(10*(1/20))) (1/20) 10 (blocks i) = true := by
  interval_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39

end SKRatio.Certificate.Data.J4K8

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K8.checks_oai := @OAI.SKRatio.Certificate.Data.J4K8.checks_oai
