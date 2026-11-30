-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow24_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:37.743756+00:00
-- url     : https://prove2.me/submissions/8003cf6d-4a1e-46d6-b93b-dac8ca884c23

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_02.hex_55.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_0_e
import Theorems.hex_86.hex_ed.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_1_e
import Theorems.hex_5a.hex_b8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_2_e
import Theorems.hex_a0.hex_07.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_3_e
import Theorems.hex_29.hex_d3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_4_e
import Theorems.hex_70.hex_2e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_5_e
import Theorems.hex_e0.hex_05.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_6_e
import Theorems.hex_cf.hex_29.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_7_e
import Theorems.hex_b3.hex_d2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_8_e
import Theorems.hex_8a.hex_b2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_9_e
import Theorems.hex_37.hex_47.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_10_e
import Theorems.hex_c7.hex_90.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_11_e
import Theorems.hex_46.hex_4c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_12_e
import Theorems.hex_53.hex_76.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_13_e
import Theorems.hex_24.hex_10.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_14_e
import Theorems.hex_75.hex_95.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_15_e
import Theorems.hex_44.hex_1a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_16_e
import Theorems.hex_bd.hex_40.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_17_e
import Theorems.hex_f6.hex_84.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_18_e
import Theorems.hex_c6.hex_5a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_19_e
import Theorems.hex_b3.hex_65.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_20_e
import Theorems.hex_b2.hex_ef.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_21_e
import Theorems.hex_3b.hex_01.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_22_e
import Theorems.hex_04.hex_0b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_23_e
import Theorems.hex_e1.hex_d3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_24_e
import Theorems.hex_1c.hex_19.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_25_e
import Theorems.hex_ba.hex_03.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_24_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow24_e_oai : ∀ j : Fin 27, Z 24 j =
    ∑ k, lowerUnit entries k 24 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_24_0_e
  · exact entry_24_1_e
  · exact entry_24_2_e
  · exact entry_24_3_e
  · exact entry_24_4_e
  · exact entry_24_5_e
  · exact entry_24_6_e
  · exact entry_24_7_e
  · exact entry_24_8_e
  · exact entry_24_9_e
  · exact entry_24_10_e
  · exact entry_24_11_e
  · exact entry_24_12_e
  · exact entry_24_13_e
  · exact entry_24_14_e
  · exact entry_24_15_e
  · exact entry_24_16_e
  · exact entry_24_17_e
  · exact entry_24_18_e
  · exact entry_24_19_e
  · exact entry_24_20_e
  · exact entry_24_21_e
  · exact entry_24_22_e
  · exact entry_24_23_e
  · exact entry_24_24_e
  · exact entry_24_25_e
  · exact entry_24_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow24_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow24_e_oai
