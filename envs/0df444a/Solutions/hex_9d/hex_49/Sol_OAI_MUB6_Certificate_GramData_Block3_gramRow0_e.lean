-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow0_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:10.916426+00:00
-- url     : https://prove2.me/submissions/e862db88-c538-4e91-8e7a-058fbecacca5

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_ed.hex_ef.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_0_e
import Theorems.hex_c0.hex_c8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_1_e
import Theorems.hex_6c.hex_e9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_2_e
import Theorems.hex_72.hex_2a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_3_e
import Theorems.hex_e7.hex_f4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_4_e
import Theorems.hex_2a.hex_1b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_5_e
import Theorems.hex_ef.hex_b4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_6_e
import Theorems.hex_f4.hex_39.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_7_e
import Theorems.hex_8e.hex_57.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_8_e
import Theorems.hex_b6.hex_8f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_9_e
import Theorems.hex_6c.hex_84.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_10_e
import Theorems.hex_9f.hex_96.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_11_e
import Theorems.hex_eb.hex_18.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_12_e
import Theorems.hex_a6.hex_6c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_13_e
import Theorems.hex_c3.hex_25.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_14_e
import Theorems.hex_b6.hex_78.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_15_e
import Theorems.hex_0a.hex_96.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_16_e
import Theorems.hex_9a.hex_3a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_17_e
import Theorems.hex_f1.hex_2b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_18_e
import Theorems.hex_1f.hex_ee.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_19_e
import Theorems.hex_28.hex_14.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_20_e
import Theorems.hex_17.hex_3a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_21_e
import Theorems.hex_6f.hex_07.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_22_e
import Theorems.hex_ac.hex_2e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_23_e
import Theorems.hex_df.hex_45.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_24_e
import Theorems.hex_37.hex_79.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_25_e
import Theorems.hex_4c.hex_6f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_0_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow0_e_oai : ∀ j : Fin 27, Z 0 j =
    ∑ k, lowerUnit entries k 0 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_0_0_e
  · exact entry_0_1_e
  · exact entry_0_2_e
  · exact entry_0_3_e
  · exact entry_0_4_e
  · exact entry_0_5_e
  · exact entry_0_6_e
  · exact entry_0_7_e
  · exact entry_0_8_e
  · exact entry_0_9_e
  · exact entry_0_10_e
  · exact entry_0_11_e
  · exact entry_0_12_e
  · exact entry_0_13_e
  · exact entry_0_14_e
  · exact entry_0_15_e
  · exact entry_0_16_e
  · exact entry_0_17_e
  · exact entry_0_18_e
  · exact entry_0_19_e
  · exact entry_0_20_e
  · exact entry_0_21_e
  · exact entry_0_22_e
  · exact entry_0_23_e
  · exact entry_0_24_e
  · exact entry_0_25_e
  · exact entry_0_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow0_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow0_e_oai
