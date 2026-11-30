-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow19_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:39.587786+00:00
-- url     : https://prove2.me/submissions/30217619-6c16-4e2b-846d-1be4f3ec4cab

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_18.hex_8b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_0_e
import Theorems.hex_86.hex_50.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_1_e
import Theorems.hex_5d.hex_23.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_2_e
import Theorems.hex_7e.hex_55.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_3_e
import Theorems.hex_06.hex_6a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_4_e
import Theorems.hex_3a.hex_f3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_5_e
import Theorems.hex_3d.hex_08.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_6_e
import Theorems.hex_2e.hex_d9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_7_e
import Theorems.hex_72.hex_57.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_8_e
import Theorems.hex_7e.hex_c0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_9_e
import Theorems.hex_63.hex_58.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_10_e
import Theorems.hex_21.hex_3a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_11_e
import Theorems.hex_cc.hex_d3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_12_e
import Theorems.hex_ca.hex_d0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_13_e
import Theorems.hex_92.hex_94.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_14_e
import Theorems.hex_4a.hex_ad.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_15_e
import Theorems.hex_a0.hex_1a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_16_e
import Theorems.hex_37.hex_59.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_17_e
import Theorems.hex_0c.hex_84.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_18_e
import Theorems.hex_62.hex_a7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_19_e
import Theorems.hex_d5.hex_72.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_20_e
import Theorems.hex_33.hex_9e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_21_e
import Theorems.hex_46.hex_0d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_22_e
import Theorems.hex_b8.hex_a4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_23_e
import Theorems.hex_8d.hex_49.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_24_e
import Theorems.hex_c4.hex_2b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_25_e
import Theorems.hex_d5.hex_04.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_19_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow19_e_oai : ∀ j : Fin 27, Z 19 j =
    ∑ k, lowerUnit entries k 19 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_19_0_e
  · exact entry_19_1_e
  · exact entry_19_2_e
  · exact entry_19_3_e
  · exact entry_19_4_e
  · exact entry_19_5_e
  · exact entry_19_6_e
  · exact entry_19_7_e
  · exact entry_19_8_e
  · exact entry_19_9_e
  · exact entry_19_10_e
  · exact entry_19_11_e
  · exact entry_19_12_e
  · exact entry_19_13_e
  · exact entry_19_14_e
  · exact entry_19_15_e
  · exact entry_19_16_e
  · exact entry_19_17_e
  · exact entry_19_18_e
  · exact entry_19_19_e
  · exact entry_19_20_e
  · exact entry_19_21_e
  · exact entry_19_22_e
  · exact entry_19_23_e
  · exact entry_19_24_e
  · exact entry_19_25_e
  · exact entry_19_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow19_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow19_e_oai
