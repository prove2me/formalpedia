-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow8_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:24.904895+00:00
-- url     : https://prove2.me/submissions/cd28fffd-7355-400f-9c57-c771de81c680

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_77.hex_6f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_0_e
import Theorems.hex_ca.hex_58.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_1_e
import Theorems.hex_ef.hex_3c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_2_e
import Theorems.hex_2d.hex_fe.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_3_e
import Theorems.hex_e5.hex_82.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_4_e
import Theorems.hex_44.hex_0a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_5_e
import Theorems.hex_73.hex_7a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_6_e
import Theorems.hex_26.hex_d9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_7_e
import Theorems.hex_b1.hex_d2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_8_e
import Theorems.hex_63.hex_11.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_9_e
import Theorems.hex_13.hex_22.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_10_e
import Theorems.hex_d1.hex_82.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_11_e
import Theorems.hex_fd.hex_73.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_12_e
import Theorems.hex_37.hex_98.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_13_e
import Theorems.hex_99.hex_23.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_14_e
import Theorems.hex_21.hex_b9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_15_e
import Theorems.hex_dd.hex_43.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_16_e
import Theorems.hex_ec.hex_bc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_17_e
import Theorems.hex_95.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_18_e
import Theorems.hex_21.hex_05.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_19_e
import Theorems.hex_ad.hex_4f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_20_e
import Theorems.hex_fb.hex_d0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_21_e
import Theorems.hex_0b.hex_b3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_22_e
import Theorems.hex_d8.hex_f9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_23_e
import Theorems.hex_91.hex_3f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_24_e
import Theorems.hex_37.hex_25.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_25_e
import Theorems.hex_d1.hex_ab.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_8_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow8_e_oai : ∀ j : Fin 27, Z 8 j =
    ∑ k, lowerUnit entries k 8 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_8_0_e
  · exact entry_8_1_e
  · exact entry_8_2_e
  · exact entry_8_3_e
  · exact entry_8_4_e
  · exact entry_8_5_e
  · exact entry_8_6_e
  · exact entry_8_7_e
  · exact entry_8_8_e
  · exact entry_8_9_e
  · exact entry_8_10_e
  · exact entry_8_11_e
  · exact entry_8_12_e
  · exact entry_8_13_e
  · exact entry_8_14_e
  · exact entry_8_15_e
  · exact entry_8_16_e
  · exact entry_8_17_e
  · exact entry_8_18_e
  · exact entry_8_19_e
  · exact entry_8_20_e
  · exact entry_8_21_e
  · exact entry_8_22_e
  · exact entry_8_23_e
  · exact entry_8_24_e
  · exact entry_8_25_e
  · exact entry_8_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow8_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow8_e_oai
