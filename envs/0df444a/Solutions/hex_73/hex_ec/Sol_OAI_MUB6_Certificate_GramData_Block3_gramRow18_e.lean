-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow18_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:34.422564+00:00
-- url     : https://prove2.me/submissions/445a60a9-4882-45c9-93ca-9fc652d658c1

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_21.hex_d7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_0_e
import Theorems.hex_50.hex_ba.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_1_e
import Theorems.hex_fa.hex_f6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_2_e
import Theorems.hex_d4.hex_38.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_3_e
import Theorems.hex_38.hex_6e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_4_e
import Theorems.hex_ad.hex_e9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_5_e
import Theorems.hex_db.hex_c1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_6_e
import Theorems.hex_38.hex_86.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_7_e
import Theorems.hex_a0.hex_2b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_8_e
import Theorems.hex_58.hex_9a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_9_e
import Theorems.hex_2a.hex_ea.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_10_e
import Theorems.hex_5a.hex_45.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_11_e
import Theorems.hex_b8.hex_48.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_12_e
import Theorems.hex_9a.hex_41.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_13_e
import Theorems.hex_47.hex_b8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_14_e
import Theorems.hex_c7.hex_47.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_15_e
import Theorems.hex_8b.hex_d8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_16_e
import Theorems.hex_a8.hex_95.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_17_e
import Theorems.hex_83.hex_0c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_18_e
import Theorems.hex_94.hex_d4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_19_e
import Theorems.hex_7c.hex_9a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_20_e
import Theorems.hex_9b.hex_16.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_21_e
import Theorems.hex_03.hex_52.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_22_e
import Theorems.hex_58.hex_b2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_23_e
import Theorems.hex_34.hex_dd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_24_e
import Theorems.hex_f6.hex_06.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_25_e
import Theorems.hex_d8.hex_8c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_18_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow18_e_oai : ∀ j : Fin 27, Z 18 j =
    ∑ k, lowerUnit entries k 18 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_18_0_e
  · exact entry_18_1_e
  · exact entry_18_2_e
  · exact entry_18_3_e
  · exact entry_18_4_e
  · exact entry_18_5_e
  · exact entry_18_6_e
  · exact entry_18_7_e
  · exact entry_18_8_e
  · exact entry_18_9_e
  · exact entry_18_10_e
  · exact entry_18_11_e
  · exact entry_18_12_e
  · exact entry_18_13_e
  · exact entry_18_14_e
  · exact entry_18_15_e
  · exact entry_18_16_e
  · exact entry_18_17_e
  · exact entry_18_18_e
  · exact entry_18_19_e
  · exact entry_18_20_e
  · exact entry_18_21_e
  · exact entry_18_22_e
  · exact entry_18_23_e
  · exact entry_18_24_e
  · exact entry_18_25_e
  · exact entry_18_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow18_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow18_e_oai
