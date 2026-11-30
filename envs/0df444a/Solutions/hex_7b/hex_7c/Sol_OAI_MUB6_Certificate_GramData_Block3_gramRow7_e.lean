-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow7_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:21.037197+00:00
-- url     : https://prove2.me/submissions/22ad72db-a984-42b7-9800-971c8eb6091c

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_98.hex_6c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_0_e
import Theorems.hex_69.hex_d3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_1_e
import Theorems.hex_3e.hex_a9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_2_e
import Theorems.hex_98.hex_7a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_3_e
import Theorems.hex_c9.hex_a2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_4_e
import Theorems.hex_20.hex_32.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_5_e
import Theorems.hex_86.hex_75.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_6_e
import Theorems.hex_80.hex_5a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_7_e
import Theorems.hex_ee.hex_aa.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_8_e
import Theorems.hex_4c.hex_88.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_9_e
import Theorems.hex_a9.hex_43.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_10_e
import Theorems.hex_11.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_11_e
import Theorems.hex_1a.hex_3d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_12_e
import Theorems.hex_df.hex_fe.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_13_e
import Theorems.hex_25.hex_41.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_14_e
import Theorems.hex_42.hex_cf.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_15_e
import Theorems.hex_37.hex_aa.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_16_e
import Theorems.hex_d8.hex_89.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_17_e
import Theorems.hex_60.hex_13.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_18_e
import Theorems.hex_d5.hex_c5.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_19_e
import Theorems.hex_d5.hex_7d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_20_e
import Theorems.hex_5e.hex_99.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_21_e
import Theorems.hex_27.hex_2c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_22_e
import Theorems.hex_1f.hex_38.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_23_e
import Theorems.hex_bc.hex_28.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_24_e
import Theorems.hex_41.hex_27.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_25_e
import Theorems.hex_20.hex_67.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_7_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow7_e_oai : ∀ j : Fin 27, Z 7 j =
    ∑ k, lowerUnit entries k 7 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_7_0_e
  · exact entry_7_1_e
  · exact entry_7_2_e
  · exact entry_7_3_e
  · exact entry_7_4_e
  · exact entry_7_5_e
  · exact entry_7_6_e
  · exact entry_7_7_e
  · exact entry_7_8_e
  · exact entry_7_9_e
  · exact entry_7_10_e
  · exact entry_7_11_e
  · exact entry_7_12_e
  · exact entry_7_13_e
  · exact entry_7_14_e
  · exact entry_7_15_e
  · exact entry_7_16_e
  · exact entry_7_17_e
  · exact entry_7_18_e
  · exact entry_7_19_e
  · exact entry_7_20_e
  · exact entry_7_21_e
  · exact entry_7_22_e
  · exact entry_7_23_e
  · exact entry_7_24_e
  · exact entry_7_25_e
  · exact entry_7_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow7_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow7_e_oai
