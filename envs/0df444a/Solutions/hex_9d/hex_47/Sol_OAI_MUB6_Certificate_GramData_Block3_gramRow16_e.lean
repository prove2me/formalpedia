-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow16_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:48.945165+00:00
-- url     : https://prove2.me/submissions/2450d4ea-64a7-425f-ac6f-4f46a5f6e067

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_b3.hex_95.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_0_e
import Theorems.hex_9f.hex_ff.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_1_e
import Theorems.hex_99.hex_9d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_2_e
import Theorems.hex_c3.hex_a9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_3_e
import Theorems.hex_03.hex_7f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_4_e
import Theorems.hex_c9.hex_cc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_5_e
import Theorems.hex_a0.hex_50.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_6_e
import Theorems.hex_78.hex_43.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_7_e
import Theorems.hex_2d.hex_d0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_8_e
import Theorems.hex_13.hex_ad.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_9_e
import Theorems.hex_da.hex_9f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_10_e
import Theorems.hex_42.hex_cd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_11_e
import Theorems.hex_6a.hex_9e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_12_e
import Theorems.hex_b8.hex_4b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_13_e
import Theorems.hex_ca.hex_a6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_14_e
import Theorems.hex_a3.hex_45.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_15_e
import Theorems.hex_81.hex_02.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_16_e
import Theorems.hex_a7.hex_29.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_17_e
import Theorems.hex_92.hex_df.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_18_e
import Theorems.hex_2e.hex_e2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_19_e
import Theorems.hex_1a.hex_fc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_20_e
import Theorems.hex_4c.hex_2e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_21_e
import Theorems.hex_fa.hex_3b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_22_e
import Theorems.hex_6e.hex_90.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_23_e
import Theorems.hex_e2.hex_24.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_24_e
import Theorems.hex_dd.hex_ae.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_25_e
import Theorems.hex_c2.hex_fe.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_16_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow16_e_oai : ∀ j : Fin 27, Z 16 j =
    ∑ k, lowerUnit entries k 16 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_16_0_e
  · exact entry_16_1_e
  · exact entry_16_2_e
  · exact entry_16_3_e
  · exact entry_16_4_e
  · exact entry_16_5_e
  · exact entry_16_6_e
  · exact entry_16_7_e
  · exact entry_16_8_e
  · exact entry_16_9_e
  · exact entry_16_10_e
  · exact entry_16_11_e
  · exact entry_16_12_e
  · exact entry_16_13_e
  · exact entry_16_14_e
  · exact entry_16_15_e
  · exact entry_16_16_e
  · exact entry_16_17_e
  · exact entry_16_18_e
  · exact entry_16_19_e
  · exact entry_16_20_e
  · exact entry_16_21_e
  · exact entry_16_22_e
  · exact entry_16_23_e
  · exact entry_16_24_e
  · exact entry_16_25_e
  · exact entry_16_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow16_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow16_e_oai
