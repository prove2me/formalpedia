-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramAssembly.Block4.indexed_entry_eval_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T09:48:52.971193+00:00
-- url     : https://prove2.me/submissions/b06e3fe1-590d-4bc0-a418-c861c53117ac

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_27.hex_00.Def_OAIQ106E007
import Definitions.hex_ec.hex_1f.Def_OAIQ106E018
import Definitions.hex_99.hex_d2.Def_OAIQ106E032
import Definitions.hex_0d.hex_29.Def_OAIQ106E043
import Definitions.hex_39.hex_08.Def_OAIQ106E151
import Theorems.hex_62.hex_0e.Thm_OAI_MUB6_Certificate_GramAssembly_Block4_entries_reindex_13_e
import Theorems.hex_04.hex_0b.Thm_OAI_MUB6_Certificate_GramAssembly_Block4_entries_reindex_16_e
import Theorems.hex_ac.hex_e4.Thm_OAI_MUB6_Certificate_GramAssembly_Block4_entries_reindex_6_e
import Theorems.hex_6d.hex_a1.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow0_e
import Theorems.hex_17.hex_92.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow10_e
import Theorems.hex_ec.hex_a4.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow11_e
import Theorems.hex_2c.hex_a6.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow12_e
import Theorems.hex_50.hex_34.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow13_e
import Theorems.hex_99.hex_b3.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow14_e
import Theorems.hex_a0.hex_69.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow15_e
import Theorems.hex_01.hex_69.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow16_e
import Theorems.hex_68.hex_1a.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow17_e
import Theorems.hex_eb.hex_aa.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow18_e
import Theorems.hex_2d.hex_cc.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow19_e
import Theorems.hex_75.hex_77.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow1_e
import Theorems.hex_c6.hex_d3.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow20_e
import Theorems.hex_cf.hex_9a.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow21_e
import Theorems.hex_8f.hex_88.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow2_e
import Theorems.hex_13.hex_a5.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow3_e
import Theorems.hex_65.hex_35.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow4_e
import Theorems.hex_56.hex_3a.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow5_e
import Theorems.hex_25.hex_f2.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow6_e
import Theorems.hex_d3.hex_fa.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow7_e
import Theorems.hex_50.hex_57.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow8_e
import Theorems.hex_d6.hex_4c.Thm_OAI_MUB6_Certificate_GramEntries_Block4_entryEvalRow9_e

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_0_0 :
    Integer.Sparse.reindex key entry_0_0 = GramEntries.Block4.entries 0 0 := by
  decide +kernel

theorem entry_reindex_0_1 :
    Integer.Sparse.reindex key entry_0_1 = GramEntries.Block4.entries 0 1 := by
  decide +kernel

theorem entry_reindex_0_2 :
    Integer.Sparse.reindex key entry_0_2 = GramEntries.Block4.entries 0 2 := by
  decide +kernel

theorem entry_reindex_0_3 :
    Integer.Sparse.reindex key entry_0_3 = GramEntries.Block4.entries 0 3 := by
  decide +kernel

theorem entry_reindex_0_4 :
    Integer.Sparse.reindex key entry_0_4 = GramEntries.Block4.entries 0 4 := by
  decide +kernel

theorem entry_reindex_0_5 :
    Integer.Sparse.reindex key entry_0_5 = GramEntries.Block4.entries 0 5 := by
  decide +kernel

theorem entry_reindex_0_6 :
    Integer.Sparse.reindex key entry_0_6 = GramEntries.Block4.entries 0 6 := by
  decide +kernel

theorem entry_reindex_0_7 :
    Integer.Sparse.reindex key entry_0_7 = GramEntries.Block4.entries 0 7 := by
  decide +kernel

theorem entry_reindex_0_8 :
    Integer.Sparse.reindex key entry_0_8 = GramEntries.Block4.entries 0 8 := by
  decide +kernel

theorem entry_reindex_0_9 :
    Integer.Sparse.reindex key entry_0_9 = GramEntries.Block4.entries 0 9 := by
  decide +kernel

theorem entry_reindex_0_10 :
    Integer.Sparse.reindex key entry_0_10 = GramEntries.Block4.entries 0 10 := by
  decide +kernel

theorem entry_reindex_0_11 :
    Integer.Sparse.reindex key entry_0_11 = GramEntries.Block4.entries 0 11 := by
  decide +kernel

theorem entry_reindex_0_12 :
    Integer.Sparse.reindex key entry_0_12 = GramEntries.Block4.entries 0 12 := by
  decide +kernel

theorem entry_reindex_0_13 :
    Integer.Sparse.reindex key entry_0_13 = GramEntries.Block4.entries 0 13 := by
  decide +kernel

theorem entry_reindex_0_14 :
    Integer.Sparse.reindex key entry_0_14 = GramEntries.Block4.entries 0 14 := by
  decide +kernel

theorem entry_reindex_0_15 :
    Integer.Sparse.reindex key entry_0_15 = GramEntries.Block4.entries 0 15 := by
  decide +kernel

theorem entry_reindex_0_16 :
    Integer.Sparse.reindex key entry_0_16 = GramEntries.Block4.entries 0 16 := by
  decide +kernel

theorem entry_reindex_0_17 :
    Integer.Sparse.reindex key entry_0_17 = GramEntries.Block4.entries 0 17 := by
  decide +kernel

theorem entry_reindex_0_18 :
    Integer.Sparse.reindex key entry_0_18 = GramEntries.Block4.entries 0 18 := by
  decide +kernel

theorem entry_reindex_0_19 :
    Integer.Sparse.reindex key entry_0_19 = GramEntries.Block4.entries 0 19 := by
  decide +kernel

theorem entry_reindex_0_20 :
    Integer.Sparse.reindex key entry_0_20 = GramEntries.Block4.entries 0 20 := by
  decide +kernel

theorem entry_reindex_0_21 :
    Integer.Sparse.reindex key entry_0_21 = GramEntries.Block4.entries 0 21 := by
  decide +kernel

theorem entries_reindex_0 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 0 j) = GramEntries.Block4.entries 0 j := by
  fin_cases j
  · exact entry_reindex_0_0
  · exact entry_reindex_0_1
  · exact entry_reindex_0_2
  · exact entry_reindex_0_3
  · exact entry_reindex_0_4
  · exact entry_reindex_0_5
  · exact entry_reindex_0_6
  · exact entry_reindex_0_7
  · exact entry_reindex_0_8
  · exact entry_reindex_0_9
  · exact entry_reindex_0_10
  · exact entry_reindex_0_11
  · exact entry_reindex_0_12
  · exact entry_reindex_0_13
  · exact entry_reindex_0_14
  · exact entry_reindex_0_15
  · exact entry_reindex_0_16
  · exact entry_reindex_0_17
  · exact entry_reindex_0_18
  · exact entry_reindex_0_19
  · exact entry_reindex_0_20
  · exact entry_reindex_0_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_1_0 :
    Integer.Sparse.reindex key entry_1_0 = GramEntries.Block4.entries 1 0 := by
  decide +kernel

theorem entry_reindex_1_1 :
    Integer.Sparse.reindex key entry_1_1 = GramEntries.Block4.entries 1 1 := by
  decide +kernel

theorem entry_reindex_1_2 :
    Integer.Sparse.reindex key entry_1_2 = GramEntries.Block4.entries 1 2 := by
  decide +kernel

theorem entry_reindex_1_3 :
    Integer.Sparse.reindex key entry_1_3 = GramEntries.Block4.entries 1 3 := by
  decide +kernel

theorem entry_reindex_1_4 :
    Integer.Sparse.reindex key entry_1_4 = GramEntries.Block4.entries 1 4 := by
  decide +kernel

theorem entry_reindex_1_5 :
    Integer.Sparse.reindex key entry_1_5 = GramEntries.Block4.entries 1 5 := by
  decide +kernel

theorem entry_reindex_1_6 :
    Integer.Sparse.reindex key entry_1_6 = GramEntries.Block4.entries 1 6 := by
  decide +kernel

theorem entry_reindex_1_7 :
    Integer.Sparse.reindex key entry_1_7 = GramEntries.Block4.entries 1 7 := by
  decide +kernel

theorem entry_reindex_1_8 :
    Integer.Sparse.reindex key entry_1_8 = GramEntries.Block4.entries 1 8 := by
  decide +kernel

theorem entry_reindex_1_9 :
    Integer.Sparse.reindex key entry_1_9 = GramEntries.Block4.entries 1 9 := by
  decide +kernel

theorem entry_reindex_1_10 :
    Integer.Sparse.reindex key entry_1_10 = GramEntries.Block4.entries 1 10 := by
  decide +kernel

theorem entry_reindex_1_11 :
    Integer.Sparse.reindex key entry_1_11 = GramEntries.Block4.entries 1 11 := by
  decide +kernel

theorem entry_reindex_1_12 :
    Integer.Sparse.reindex key entry_1_12 = GramEntries.Block4.entries 1 12 := by
  decide +kernel

theorem entry_reindex_1_13 :
    Integer.Sparse.reindex key entry_1_13 = GramEntries.Block4.entries 1 13 := by
  decide +kernel

theorem entry_reindex_1_14 :
    Integer.Sparse.reindex key entry_1_14 = GramEntries.Block4.entries 1 14 := by
  decide +kernel

theorem entry_reindex_1_15 :
    Integer.Sparse.reindex key entry_1_15 = GramEntries.Block4.entries 1 15 := by
  decide +kernel

theorem entry_reindex_1_16 :
    Integer.Sparse.reindex key entry_1_16 = GramEntries.Block4.entries 1 16 := by
  decide +kernel

theorem entry_reindex_1_17 :
    Integer.Sparse.reindex key entry_1_17 = GramEntries.Block4.entries 1 17 := by
  decide +kernel

theorem entry_reindex_1_18 :
    Integer.Sparse.reindex key entry_1_18 = GramEntries.Block4.entries 1 18 := by
  decide +kernel

theorem entry_reindex_1_19 :
    Integer.Sparse.reindex key entry_1_19 = GramEntries.Block4.entries 1 19 := by
  decide +kernel

theorem entry_reindex_1_20 :
    Integer.Sparse.reindex key entry_1_20 = GramEntries.Block4.entries 1 20 := by
  decide +kernel

theorem entry_reindex_1_21 :
    Integer.Sparse.reindex key entry_1_21 = GramEntries.Block4.entries 1 21 := by
  decide +kernel

theorem entries_reindex_1 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 1 j) = GramEntries.Block4.entries 1 j := by
  fin_cases j
  · exact entry_reindex_1_0
  · exact entry_reindex_1_1
  · exact entry_reindex_1_2
  · exact entry_reindex_1_3
  · exact entry_reindex_1_4
  · exact entry_reindex_1_5
  · exact entry_reindex_1_6
  · exact entry_reindex_1_7
  · exact entry_reindex_1_8
  · exact entry_reindex_1_9
  · exact entry_reindex_1_10
  · exact entry_reindex_1_11
  · exact entry_reindex_1_12
  · exact entry_reindex_1_13
  · exact entry_reindex_1_14
  · exact entry_reindex_1_15
  · exact entry_reindex_1_16
  · exact entry_reindex_1_17
  · exact entry_reindex_1_18
  · exact entry_reindex_1_19
  · exact entry_reindex_1_20
  · exact entry_reindex_1_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_10_0 :
    Integer.Sparse.reindex key entry_10_0 = GramEntries.Block4.entries 10 0 := by
  decide +kernel

theorem entry_reindex_10_1 :
    Integer.Sparse.reindex key entry_10_1 = GramEntries.Block4.entries 10 1 := by
  decide +kernel

theorem entry_reindex_10_2 :
    Integer.Sparse.reindex key entry_10_2 = GramEntries.Block4.entries 10 2 := by
  decide +kernel

theorem entry_reindex_10_3 :
    Integer.Sparse.reindex key entry_10_3 = GramEntries.Block4.entries 10 3 := by
  decide +kernel

theorem entry_reindex_10_4 :
    Integer.Sparse.reindex key entry_10_4 = GramEntries.Block4.entries 10 4 := by
  decide +kernel

theorem entry_reindex_10_5 :
    Integer.Sparse.reindex key entry_10_5 = GramEntries.Block4.entries 10 5 := by
  decide +kernel

theorem entry_reindex_10_6 :
    Integer.Sparse.reindex key entry_10_6 = GramEntries.Block4.entries 10 6 := by
  decide +kernel

theorem entry_reindex_10_7 :
    Integer.Sparse.reindex key entry_10_7 = GramEntries.Block4.entries 10 7 := by
  decide +kernel

theorem entry_reindex_10_8 :
    Integer.Sparse.reindex key entry_10_8 = GramEntries.Block4.entries 10 8 := by
  decide +kernel

theorem entry_reindex_10_9 :
    Integer.Sparse.reindex key entry_10_9 = GramEntries.Block4.entries 10 9 := by
  decide +kernel

theorem entry_reindex_10_10 :
    Integer.Sparse.reindex key entry_10_10 = GramEntries.Block4.entries 10 10 := by
  decide +kernel

theorem entry_reindex_10_11 :
    Integer.Sparse.reindex key entry_10_11 = GramEntries.Block4.entries 10 11 := by
  decide +kernel

theorem entry_reindex_10_12 :
    Integer.Sparse.reindex key entry_10_12 = GramEntries.Block4.entries 10 12 := by
  decide +kernel

theorem entry_reindex_10_13 :
    Integer.Sparse.reindex key entry_10_13 = GramEntries.Block4.entries 10 13 := by
  decide +kernel

theorem entry_reindex_10_14 :
    Integer.Sparse.reindex key entry_10_14 = GramEntries.Block4.entries 10 14 := by
  decide +kernel

theorem entry_reindex_10_15 :
    Integer.Sparse.reindex key entry_10_15 = GramEntries.Block4.entries 10 15 := by
  decide +kernel

theorem entry_reindex_10_16 :
    Integer.Sparse.reindex key entry_10_16 = GramEntries.Block4.entries 10 16 := by
  decide +kernel

theorem entry_reindex_10_17 :
    Integer.Sparse.reindex key entry_10_17 = GramEntries.Block4.entries 10 17 := by
  decide +kernel

theorem entry_reindex_10_18 :
    Integer.Sparse.reindex key entry_10_18 = GramEntries.Block4.entries 10 18 := by
  decide +kernel

theorem entry_reindex_10_19 :
    Integer.Sparse.reindex key entry_10_19 = GramEntries.Block4.entries 10 19 := by
  decide +kernel

theorem entry_reindex_10_20 :
    Integer.Sparse.reindex key entry_10_20 = GramEntries.Block4.entries 10 20 := by
  decide +kernel

theorem entry_reindex_10_21 :
    Integer.Sparse.reindex key entry_10_21 = GramEntries.Block4.entries 10 21 := by
  decide +kernel

theorem entries_reindex_10 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 10 j) = GramEntries.Block4.entries 10 j := by
  fin_cases j
  · exact entry_reindex_10_0
  · exact entry_reindex_10_1
  · exact entry_reindex_10_2
  · exact entry_reindex_10_3
  · exact entry_reindex_10_4
  · exact entry_reindex_10_5
  · exact entry_reindex_10_6
  · exact entry_reindex_10_7
  · exact entry_reindex_10_8
  · exact entry_reindex_10_9
  · exact entry_reindex_10_10
  · exact entry_reindex_10_11
  · exact entry_reindex_10_12
  · exact entry_reindex_10_13
  · exact entry_reindex_10_14
  · exact entry_reindex_10_15
  · exact entry_reindex_10_16
  · exact entry_reindex_10_17
  · exact entry_reindex_10_18
  · exact entry_reindex_10_19
  · exact entry_reindex_10_20
  · exact entry_reindex_10_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_11_0 :
    Integer.Sparse.reindex key entry_11_0 = GramEntries.Block4.entries 11 0 := by
  decide +kernel

theorem entry_reindex_11_1 :
    Integer.Sparse.reindex key entry_11_1 = GramEntries.Block4.entries 11 1 := by
  decide +kernel

theorem entry_reindex_11_2 :
    Integer.Sparse.reindex key entry_11_2 = GramEntries.Block4.entries 11 2 := by
  decide +kernel

theorem entry_reindex_11_3 :
    Integer.Sparse.reindex key entry_11_3 = GramEntries.Block4.entries 11 3 := by
  decide +kernel

theorem entry_reindex_11_4 :
    Integer.Sparse.reindex key entry_11_4 = GramEntries.Block4.entries 11 4 := by
  decide +kernel

theorem entry_reindex_11_5 :
    Integer.Sparse.reindex key entry_11_5 = GramEntries.Block4.entries 11 5 := by
  decide +kernel

theorem entry_reindex_11_6 :
    Integer.Sparse.reindex key entry_11_6 = GramEntries.Block4.entries 11 6 := by
  decide +kernel

theorem entry_reindex_11_7 :
    Integer.Sparse.reindex key entry_11_7 = GramEntries.Block4.entries 11 7 := by
  decide +kernel

theorem entry_reindex_11_8 :
    Integer.Sparse.reindex key entry_11_8 = GramEntries.Block4.entries 11 8 := by
  decide +kernel

theorem entry_reindex_11_9 :
    Integer.Sparse.reindex key entry_11_9 = GramEntries.Block4.entries 11 9 := by
  decide +kernel

theorem entry_reindex_11_10 :
    Integer.Sparse.reindex key entry_11_10 = GramEntries.Block4.entries 11 10 := by
  decide +kernel

theorem entry_reindex_11_11 :
    Integer.Sparse.reindex key entry_11_11 = GramEntries.Block4.entries 11 11 := by
  decide +kernel

theorem entry_reindex_11_12 :
    Integer.Sparse.reindex key entry_11_12 = GramEntries.Block4.entries 11 12 := by
  decide +kernel

theorem entry_reindex_11_13 :
    Integer.Sparse.reindex key entry_11_13 = GramEntries.Block4.entries 11 13 := by
  decide +kernel

theorem entry_reindex_11_14 :
    Integer.Sparse.reindex key entry_11_14 = GramEntries.Block4.entries 11 14 := by
  decide +kernel

theorem entry_reindex_11_15 :
    Integer.Sparse.reindex key entry_11_15 = GramEntries.Block4.entries 11 15 := by
  decide +kernel

theorem entry_reindex_11_16 :
    Integer.Sparse.reindex key entry_11_16 = GramEntries.Block4.entries 11 16 := by
  decide +kernel

theorem entry_reindex_11_17 :
    Integer.Sparse.reindex key entry_11_17 = GramEntries.Block4.entries 11 17 := by
  decide +kernel

theorem entry_reindex_11_18 :
    Integer.Sparse.reindex key entry_11_18 = GramEntries.Block4.entries 11 18 := by
  decide +kernel

theorem entry_reindex_11_19 :
    Integer.Sparse.reindex key entry_11_19 = GramEntries.Block4.entries 11 19 := by
  decide +kernel

theorem entry_reindex_11_20 :
    Integer.Sparse.reindex key entry_11_20 = GramEntries.Block4.entries 11 20 := by
  decide +kernel

theorem entry_reindex_11_21 :
    Integer.Sparse.reindex key entry_11_21 = GramEntries.Block4.entries 11 21 := by
  decide +kernel

theorem entries_reindex_11 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 11 j) = GramEntries.Block4.entries 11 j := by
  fin_cases j
  · exact entry_reindex_11_0
  · exact entry_reindex_11_1
  · exact entry_reindex_11_2
  · exact entry_reindex_11_3
  · exact entry_reindex_11_4
  · exact entry_reindex_11_5
  · exact entry_reindex_11_6
  · exact entry_reindex_11_7
  · exact entry_reindex_11_8
  · exact entry_reindex_11_9
  · exact entry_reindex_11_10
  · exact entry_reindex_11_11
  · exact entry_reindex_11_12
  · exact entry_reindex_11_13
  · exact entry_reindex_11_14
  · exact entry_reindex_11_15
  · exact entry_reindex_11_16
  · exact entry_reindex_11_17
  · exact entry_reindex_11_18
  · exact entry_reindex_11_19
  · exact entry_reindex_11_20
  · exact entry_reindex_11_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_12_0 :
    Integer.Sparse.reindex key entry_12_0 = GramEntries.Block4.entries 12 0 := by
  decide +kernel

theorem entry_reindex_12_1 :
    Integer.Sparse.reindex key entry_12_1 = GramEntries.Block4.entries 12 1 := by
  decide +kernel

theorem entry_reindex_12_2 :
    Integer.Sparse.reindex key entry_12_2 = GramEntries.Block4.entries 12 2 := by
  decide +kernel

theorem entry_reindex_12_3 :
    Integer.Sparse.reindex key entry_12_3 = GramEntries.Block4.entries 12 3 := by
  decide +kernel

theorem entry_reindex_12_4 :
    Integer.Sparse.reindex key entry_12_4 = GramEntries.Block4.entries 12 4 := by
  decide +kernel

theorem entry_reindex_12_5 :
    Integer.Sparse.reindex key entry_12_5 = GramEntries.Block4.entries 12 5 := by
  decide +kernel

theorem entry_reindex_12_6 :
    Integer.Sparse.reindex key entry_12_6 = GramEntries.Block4.entries 12 6 := by
  decide +kernel

theorem entry_reindex_12_7 :
    Integer.Sparse.reindex key entry_12_7 = GramEntries.Block4.entries 12 7 := by
  decide +kernel

theorem entry_reindex_12_8 :
    Integer.Sparse.reindex key entry_12_8 = GramEntries.Block4.entries 12 8 := by
  decide +kernel

theorem entry_reindex_12_9 :
    Integer.Sparse.reindex key entry_12_9 = GramEntries.Block4.entries 12 9 := by
  decide +kernel

theorem entry_reindex_12_10 :
    Integer.Sparse.reindex key entry_12_10 = GramEntries.Block4.entries 12 10 := by
  decide +kernel

theorem entry_reindex_12_11 :
    Integer.Sparse.reindex key entry_12_11 = GramEntries.Block4.entries 12 11 := by
  decide +kernel

theorem entry_reindex_12_12 :
    Integer.Sparse.reindex key entry_12_12 = GramEntries.Block4.entries 12 12 := by
  decide +kernel

theorem entry_reindex_12_13 :
    Integer.Sparse.reindex key entry_12_13 = GramEntries.Block4.entries 12 13 := by
  decide +kernel

theorem entry_reindex_12_14 :
    Integer.Sparse.reindex key entry_12_14 = GramEntries.Block4.entries 12 14 := by
  decide +kernel

theorem entry_reindex_12_15 :
    Integer.Sparse.reindex key entry_12_15 = GramEntries.Block4.entries 12 15 := by
  decide +kernel

theorem entry_reindex_12_16 :
    Integer.Sparse.reindex key entry_12_16 = GramEntries.Block4.entries 12 16 := by
  decide +kernel

theorem entry_reindex_12_17 :
    Integer.Sparse.reindex key entry_12_17 = GramEntries.Block4.entries 12 17 := by
  decide +kernel

theorem entry_reindex_12_18 :
    Integer.Sparse.reindex key entry_12_18 = GramEntries.Block4.entries 12 18 := by
  decide +kernel

theorem entry_reindex_12_19 :
    Integer.Sparse.reindex key entry_12_19 = GramEntries.Block4.entries 12 19 := by
  decide +kernel

theorem entry_reindex_12_20 :
    Integer.Sparse.reindex key entry_12_20 = GramEntries.Block4.entries 12 20 := by
  decide +kernel

theorem entry_reindex_12_21 :
    Integer.Sparse.reindex key entry_12_21 = GramEntries.Block4.entries 12 21 := by
  decide +kernel

theorem entries_reindex_12 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 12 j) = GramEntries.Block4.entries 12 j := by
  fin_cases j
  · exact entry_reindex_12_0
  · exact entry_reindex_12_1
  · exact entry_reindex_12_2
  · exact entry_reindex_12_3
  · exact entry_reindex_12_4
  · exact entry_reindex_12_5
  · exact entry_reindex_12_6
  · exact entry_reindex_12_7
  · exact entry_reindex_12_8
  · exact entry_reindex_12_9
  · exact entry_reindex_12_10
  · exact entry_reindex_12_11
  · exact entry_reindex_12_12
  · exact entry_reindex_12_13
  · exact entry_reindex_12_14
  · exact entry_reindex_12_15
  · exact entry_reindex_12_16
  · exact entry_reindex_12_17
  · exact entry_reindex_12_18
  · exact entry_reindex_12_19
  · exact entry_reindex_12_20
  · exact entry_reindex_12_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_14_0 :
    Integer.Sparse.reindex key entry_14_0 = GramEntries.Block4.entries 14 0 := by
  decide +kernel

theorem entry_reindex_14_1 :
    Integer.Sparse.reindex key entry_14_1 = GramEntries.Block4.entries 14 1 := by
  decide +kernel

theorem entry_reindex_14_2 :
    Integer.Sparse.reindex key entry_14_2 = GramEntries.Block4.entries 14 2 := by
  decide +kernel

theorem entry_reindex_14_3 :
    Integer.Sparse.reindex key entry_14_3 = GramEntries.Block4.entries 14 3 := by
  decide +kernel

theorem entry_reindex_14_4 :
    Integer.Sparse.reindex key entry_14_4 = GramEntries.Block4.entries 14 4 := by
  decide +kernel

theorem entry_reindex_14_5 :
    Integer.Sparse.reindex key entry_14_5 = GramEntries.Block4.entries 14 5 := by
  decide +kernel

theorem entry_reindex_14_6 :
    Integer.Sparse.reindex key entry_14_6 = GramEntries.Block4.entries 14 6 := by
  decide +kernel

theorem entry_reindex_14_7 :
    Integer.Sparse.reindex key entry_14_7 = GramEntries.Block4.entries 14 7 := by
  decide +kernel

theorem entry_reindex_14_8 :
    Integer.Sparse.reindex key entry_14_8 = GramEntries.Block4.entries 14 8 := by
  decide +kernel

theorem entry_reindex_14_9 :
    Integer.Sparse.reindex key entry_14_9 = GramEntries.Block4.entries 14 9 := by
  decide +kernel

theorem entry_reindex_14_10 :
    Integer.Sparse.reindex key entry_14_10 = GramEntries.Block4.entries 14 10 := by
  decide +kernel

theorem entry_reindex_14_11 :
    Integer.Sparse.reindex key entry_14_11 = GramEntries.Block4.entries 14 11 := by
  decide +kernel

theorem entry_reindex_14_12 :
    Integer.Sparse.reindex key entry_14_12 = GramEntries.Block4.entries 14 12 := by
  decide +kernel

theorem entry_reindex_14_13 :
    Integer.Sparse.reindex key entry_14_13 = GramEntries.Block4.entries 14 13 := by
  decide +kernel

theorem entry_reindex_14_14 :
    Integer.Sparse.reindex key entry_14_14 = GramEntries.Block4.entries 14 14 := by
  decide +kernel

theorem entry_reindex_14_15 :
    Integer.Sparse.reindex key entry_14_15 = GramEntries.Block4.entries 14 15 := by
  decide +kernel

theorem entry_reindex_14_16 :
    Integer.Sparse.reindex key entry_14_16 = GramEntries.Block4.entries 14 16 := by
  decide +kernel

theorem entry_reindex_14_17 :
    Integer.Sparse.reindex key entry_14_17 = GramEntries.Block4.entries 14 17 := by
  decide +kernel

theorem entry_reindex_14_18 :
    Integer.Sparse.reindex key entry_14_18 = GramEntries.Block4.entries 14 18 := by
  decide +kernel

theorem entry_reindex_14_19 :
    Integer.Sparse.reindex key entry_14_19 = GramEntries.Block4.entries 14 19 := by
  decide +kernel

theorem entry_reindex_14_20 :
    Integer.Sparse.reindex key entry_14_20 = GramEntries.Block4.entries 14 20 := by
  decide +kernel

theorem entry_reindex_14_21 :
    Integer.Sparse.reindex key entry_14_21 = GramEntries.Block4.entries 14 21 := by
  decide +kernel

theorem entries_reindex_14 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 14 j) = GramEntries.Block4.entries 14 j := by
  fin_cases j
  · exact entry_reindex_14_0
  · exact entry_reindex_14_1
  · exact entry_reindex_14_2
  · exact entry_reindex_14_3
  · exact entry_reindex_14_4
  · exact entry_reindex_14_5
  · exact entry_reindex_14_6
  · exact entry_reindex_14_7
  · exact entry_reindex_14_8
  · exact entry_reindex_14_9
  · exact entry_reindex_14_10
  · exact entry_reindex_14_11
  · exact entry_reindex_14_12
  · exact entry_reindex_14_13
  · exact entry_reindex_14_14
  · exact entry_reindex_14_15
  · exact entry_reindex_14_16
  · exact entry_reindex_14_17
  · exact entry_reindex_14_18
  · exact entry_reindex_14_19
  · exact entry_reindex_14_20
  · exact entry_reindex_14_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_15_0 :
    Integer.Sparse.reindex key entry_15_0 = GramEntries.Block4.entries 15 0 := by
  decide +kernel

theorem entry_reindex_15_1 :
    Integer.Sparse.reindex key entry_15_1 = GramEntries.Block4.entries 15 1 := by
  decide +kernel

theorem entry_reindex_15_2 :
    Integer.Sparse.reindex key entry_15_2 = GramEntries.Block4.entries 15 2 := by
  decide +kernel

theorem entry_reindex_15_3 :
    Integer.Sparse.reindex key entry_15_3 = GramEntries.Block4.entries 15 3 := by
  decide +kernel

theorem entry_reindex_15_4 :
    Integer.Sparse.reindex key entry_15_4 = GramEntries.Block4.entries 15 4 := by
  decide +kernel

theorem entry_reindex_15_5 :
    Integer.Sparse.reindex key entry_15_5 = GramEntries.Block4.entries 15 5 := by
  decide +kernel

theorem entry_reindex_15_6 :
    Integer.Sparse.reindex key entry_15_6 = GramEntries.Block4.entries 15 6 := by
  decide +kernel

theorem entry_reindex_15_7 :
    Integer.Sparse.reindex key entry_15_7 = GramEntries.Block4.entries 15 7 := by
  decide +kernel

theorem entry_reindex_15_8 :
    Integer.Sparse.reindex key entry_15_8 = GramEntries.Block4.entries 15 8 := by
  decide +kernel

theorem entry_reindex_15_9 :
    Integer.Sparse.reindex key entry_15_9 = GramEntries.Block4.entries 15 9 := by
  decide +kernel

theorem entry_reindex_15_10 :
    Integer.Sparse.reindex key entry_15_10 = GramEntries.Block4.entries 15 10 := by
  decide +kernel

theorem entry_reindex_15_11 :
    Integer.Sparse.reindex key entry_15_11 = GramEntries.Block4.entries 15 11 := by
  decide +kernel

theorem entry_reindex_15_12 :
    Integer.Sparse.reindex key entry_15_12 = GramEntries.Block4.entries 15 12 := by
  decide +kernel

theorem entry_reindex_15_13 :
    Integer.Sparse.reindex key entry_15_13 = GramEntries.Block4.entries 15 13 := by
  decide +kernel

theorem entry_reindex_15_14 :
    Integer.Sparse.reindex key entry_15_14 = GramEntries.Block4.entries 15 14 := by
  decide +kernel

theorem entry_reindex_15_15 :
    Integer.Sparse.reindex key entry_15_15 = GramEntries.Block4.entries 15 15 := by
  decide +kernel

theorem entry_reindex_15_16 :
    Integer.Sparse.reindex key entry_15_16 = GramEntries.Block4.entries 15 16 := by
  decide +kernel

theorem entry_reindex_15_17 :
    Integer.Sparse.reindex key entry_15_17 = GramEntries.Block4.entries 15 17 := by
  decide +kernel

theorem entry_reindex_15_18 :
    Integer.Sparse.reindex key entry_15_18 = GramEntries.Block4.entries 15 18 := by
  decide +kernel

theorem entry_reindex_15_19 :
    Integer.Sparse.reindex key entry_15_19 = GramEntries.Block4.entries 15 19 := by
  decide +kernel

theorem entry_reindex_15_20 :
    Integer.Sparse.reindex key entry_15_20 = GramEntries.Block4.entries 15 20 := by
  decide +kernel

theorem entry_reindex_15_21 :
    Integer.Sparse.reindex key entry_15_21 = GramEntries.Block4.entries 15 21 := by
  decide +kernel

theorem entries_reindex_15 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 15 j) = GramEntries.Block4.entries 15 j := by
  fin_cases j
  · exact entry_reindex_15_0
  · exact entry_reindex_15_1
  · exact entry_reindex_15_2
  · exact entry_reindex_15_3
  · exact entry_reindex_15_4
  · exact entry_reindex_15_5
  · exact entry_reindex_15_6
  · exact entry_reindex_15_7
  · exact entry_reindex_15_8
  · exact entry_reindex_15_9
  · exact entry_reindex_15_10
  · exact entry_reindex_15_11
  · exact entry_reindex_15_12
  · exact entry_reindex_15_13
  · exact entry_reindex_15_14
  · exact entry_reindex_15_15
  · exact entry_reindex_15_16
  · exact entry_reindex_15_17
  · exact entry_reindex_15_18
  · exact entry_reindex_15_19
  · exact entry_reindex_15_20
  · exact entry_reindex_15_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_17_0 :
    Integer.Sparse.reindex key entry_17_0 = GramEntries.Block4.entries 17 0 := by
  decide +kernel

theorem entry_reindex_17_1 :
    Integer.Sparse.reindex key entry_17_1 = GramEntries.Block4.entries 17 1 := by
  decide +kernel

theorem entry_reindex_17_2 :
    Integer.Sparse.reindex key entry_17_2 = GramEntries.Block4.entries 17 2 := by
  decide +kernel

theorem entry_reindex_17_3 :
    Integer.Sparse.reindex key entry_17_3 = GramEntries.Block4.entries 17 3 := by
  decide +kernel

theorem entry_reindex_17_4 :
    Integer.Sparse.reindex key entry_17_4 = GramEntries.Block4.entries 17 4 := by
  decide +kernel

theorem entry_reindex_17_5 :
    Integer.Sparse.reindex key entry_17_5 = GramEntries.Block4.entries 17 5 := by
  decide +kernel

theorem entry_reindex_17_6 :
    Integer.Sparse.reindex key entry_17_6 = GramEntries.Block4.entries 17 6 := by
  decide +kernel

theorem entry_reindex_17_7 :
    Integer.Sparse.reindex key entry_17_7 = GramEntries.Block4.entries 17 7 := by
  decide +kernel

theorem entry_reindex_17_8 :
    Integer.Sparse.reindex key entry_17_8 = GramEntries.Block4.entries 17 8 := by
  decide +kernel

theorem entry_reindex_17_9 :
    Integer.Sparse.reindex key entry_17_9 = GramEntries.Block4.entries 17 9 := by
  decide +kernel

theorem entry_reindex_17_10 :
    Integer.Sparse.reindex key entry_17_10 = GramEntries.Block4.entries 17 10 := by
  decide +kernel

theorem entry_reindex_17_11 :
    Integer.Sparse.reindex key entry_17_11 = GramEntries.Block4.entries 17 11 := by
  decide +kernel

theorem entry_reindex_17_12 :
    Integer.Sparse.reindex key entry_17_12 = GramEntries.Block4.entries 17 12 := by
  decide +kernel

theorem entry_reindex_17_13 :
    Integer.Sparse.reindex key entry_17_13 = GramEntries.Block4.entries 17 13 := by
  decide +kernel

theorem entry_reindex_17_14 :
    Integer.Sparse.reindex key entry_17_14 = GramEntries.Block4.entries 17 14 := by
  decide +kernel

theorem entry_reindex_17_15 :
    Integer.Sparse.reindex key entry_17_15 = GramEntries.Block4.entries 17 15 := by
  decide +kernel

theorem entry_reindex_17_16 :
    Integer.Sparse.reindex key entry_17_16 = GramEntries.Block4.entries 17 16 := by
  decide +kernel

theorem entry_reindex_17_17 :
    Integer.Sparse.reindex key entry_17_17 = GramEntries.Block4.entries 17 17 := by
  decide +kernel

theorem entry_reindex_17_18 :
    Integer.Sparse.reindex key entry_17_18 = GramEntries.Block4.entries 17 18 := by
  decide +kernel

theorem entry_reindex_17_19 :
    Integer.Sparse.reindex key entry_17_19 = GramEntries.Block4.entries 17 19 := by
  decide +kernel

theorem entry_reindex_17_20 :
    Integer.Sparse.reindex key entry_17_20 = GramEntries.Block4.entries 17 20 := by
  decide +kernel

theorem entry_reindex_17_21 :
    Integer.Sparse.reindex key entry_17_21 = GramEntries.Block4.entries 17 21 := by
  decide +kernel

theorem entries_reindex_17 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 17 j) = GramEntries.Block4.entries 17 j := by
  fin_cases j
  · exact entry_reindex_17_0
  · exact entry_reindex_17_1
  · exact entry_reindex_17_2
  · exact entry_reindex_17_3
  · exact entry_reindex_17_4
  · exact entry_reindex_17_5
  · exact entry_reindex_17_6
  · exact entry_reindex_17_7
  · exact entry_reindex_17_8
  · exact entry_reindex_17_9
  · exact entry_reindex_17_10
  · exact entry_reindex_17_11
  · exact entry_reindex_17_12
  · exact entry_reindex_17_13
  · exact entry_reindex_17_14
  · exact entry_reindex_17_15
  · exact entry_reindex_17_16
  · exact entry_reindex_17_17
  · exact entry_reindex_17_18
  · exact entry_reindex_17_19
  · exact entry_reindex_17_20
  · exact entry_reindex_17_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_18_0 :
    Integer.Sparse.reindex key entry_18_0 = GramEntries.Block4.entries 18 0 := by
  decide +kernel

theorem entry_reindex_18_1 :
    Integer.Sparse.reindex key entry_18_1 = GramEntries.Block4.entries 18 1 := by
  decide +kernel

theorem entry_reindex_18_2 :
    Integer.Sparse.reindex key entry_18_2 = GramEntries.Block4.entries 18 2 := by
  decide +kernel

theorem entry_reindex_18_3 :
    Integer.Sparse.reindex key entry_18_3 = GramEntries.Block4.entries 18 3 := by
  decide +kernel

theorem entry_reindex_18_4 :
    Integer.Sparse.reindex key entry_18_4 = GramEntries.Block4.entries 18 4 := by
  decide +kernel

theorem entry_reindex_18_5 :
    Integer.Sparse.reindex key entry_18_5 = GramEntries.Block4.entries 18 5 := by
  decide +kernel

theorem entry_reindex_18_6 :
    Integer.Sparse.reindex key entry_18_6 = GramEntries.Block4.entries 18 6 := by
  decide +kernel

theorem entry_reindex_18_7 :
    Integer.Sparse.reindex key entry_18_7 = GramEntries.Block4.entries 18 7 := by
  decide +kernel

theorem entry_reindex_18_8 :
    Integer.Sparse.reindex key entry_18_8 = GramEntries.Block4.entries 18 8 := by
  decide +kernel

theorem entry_reindex_18_9 :
    Integer.Sparse.reindex key entry_18_9 = GramEntries.Block4.entries 18 9 := by
  decide +kernel

theorem entry_reindex_18_10 :
    Integer.Sparse.reindex key entry_18_10 = GramEntries.Block4.entries 18 10 := by
  decide +kernel

theorem entry_reindex_18_11 :
    Integer.Sparse.reindex key entry_18_11 = GramEntries.Block4.entries 18 11 := by
  decide +kernel

theorem entry_reindex_18_12 :
    Integer.Sparse.reindex key entry_18_12 = GramEntries.Block4.entries 18 12 := by
  decide +kernel

theorem entry_reindex_18_13 :
    Integer.Sparse.reindex key entry_18_13 = GramEntries.Block4.entries 18 13 := by
  decide +kernel

theorem entry_reindex_18_14 :
    Integer.Sparse.reindex key entry_18_14 = GramEntries.Block4.entries 18 14 := by
  decide +kernel

theorem entry_reindex_18_15 :
    Integer.Sparse.reindex key entry_18_15 = GramEntries.Block4.entries 18 15 := by
  decide +kernel

theorem entry_reindex_18_16 :
    Integer.Sparse.reindex key entry_18_16 = GramEntries.Block4.entries 18 16 := by
  decide +kernel

theorem entry_reindex_18_17 :
    Integer.Sparse.reindex key entry_18_17 = GramEntries.Block4.entries 18 17 := by
  decide +kernel

theorem entry_reindex_18_18 :
    Integer.Sparse.reindex key entry_18_18 = GramEntries.Block4.entries 18 18 := by
  decide +kernel

theorem entry_reindex_18_19 :
    Integer.Sparse.reindex key entry_18_19 = GramEntries.Block4.entries 18 19 := by
  decide +kernel

theorem entry_reindex_18_20 :
    Integer.Sparse.reindex key entry_18_20 = GramEntries.Block4.entries 18 20 := by
  decide +kernel

theorem entry_reindex_18_21 :
    Integer.Sparse.reindex key entry_18_21 = GramEntries.Block4.entries 18 21 := by
  decide +kernel

theorem entries_reindex_18 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 18 j) = GramEntries.Block4.entries 18 j := by
  fin_cases j
  · exact entry_reindex_18_0
  · exact entry_reindex_18_1
  · exact entry_reindex_18_2
  · exact entry_reindex_18_3
  · exact entry_reindex_18_4
  · exact entry_reindex_18_5
  · exact entry_reindex_18_6
  · exact entry_reindex_18_7
  · exact entry_reindex_18_8
  · exact entry_reindex_18_9
  · exact entry_reindex_18_10
  · exact entry_reindex_18_11
  · exact entry_reindex_18_12
  · exact entry_reindex_18_13
  · exact entry_reindex_18_14
  · exact entry_reindex_18_15
  · exact entry_reindex_18_16
  · exact entry_reindex_18_17
  · exact entry_reindex_18_18
  · exact entry_reindex_18_19
  · exact entry_reindex_18_20
  · exact entry_reindex_18_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_19_0 :
    Integer.Sparse.reindex key entry_19_0 = GramEntries.Block4.entries 19 0 := by
  decide +kernel

theorem entry_reindex_19_1 :
    Integer.Sparse.reindex key entry_19_1 = GramEntries.Block4.entries 19 1 := by
  decide +kernel

theorem entry_reindex_19_2 :
    Integer.Sparse.reindex key entry_19_2 = GramEntries.Block4.entries 19 2 := by
  decide +kernel

theorem entry_reindex_19_3 :
    Integer.Sparse.reindex key entry_19_3 = GramEntries.Block4.entries 19 3 := by
  decide +kernel

theorem entry_reindex_19_4 :
    Integer.Sparse.reindex key entry_19_4 = GramEntries.Block4.entries 19 4 := by
  decide +kernel

theorem entry_reindex_19_5 :
    Integer.Sparse.reindex key entry_19_5 = GramEntries.Block4.entries 19 5 := by
  decide +kernel

theorem entry_reindex_19_6 :
    Integer.Sparse.reindex key entry_19_6 = GramEntries.Block4.entries 19 6 := by
  decide +kernel

theorem entry_reindex_19_7 :
    Integer.Sparse.reindex key entry_19_7 = GramEntries.Block4.entries 19 7 := by
  decide +kernel

theorem entry_reindex_19_8 :
    Integer.Sparse.reindex key entry_19_8 = GramEntries.Block4.entries 19 8 := by
  decide +kernel

theorem entry_reindex_19_9 :
    Integer.Sparse.reindex key entry_19_9 = GramEntries.Block4.entries 19 9 := by
  decide +kernel

theorem entry_reindex_19_10 :
    Integer.Sparse.reindex key entry_19_10 = GramEntries.Block4.entries 19 10 := by
  decide +kernel

theorem entry_reindex_19_11 :
    Integer.Sparse.reindex key entry_19_11 = GramEntries.Block4.entries 19 11 := by
  decide +kernel

theorem entry_reindex_19_12 :
    Integer.Sparse.reindex key entry_19_12 = GramEntries.Block4.entries 19 12 := by
  decide +kernel

theorem entry_reindex_19_13 :
    Integer.Sparse.reindex key entry_19_13 = GramEntries.Block4.entries 19 13 := by
  decide +kernel

theorem entry_reindex_19_14 :
    Integer.Sparse.reindex key entry_19_14 = GramEntries.Block4.entries 19 14 := by
  decide +kernel

theorem entry_reindex_19_15 :
    Integer.Sparse.reindex key entry_19_15 = GramEntries.Block4.entries 19 15 := by
  decide +kernel

theorem entry_reindex_19_16 :
    Integer.Sparse.reindex key entry_19_16 = GramEntries.Block4.entries 19 16 := by
  decide +kernel

theorem entry_reindex_19_17 :
    Integer.Sparse.reindex key entry_19_17 = GramEntries.Block4.entries 19 17 := by
  decide +kernel

theorem entry_reindex_19_18 :
    Integer.Sparse.reindex key entry_19_18 = GramEntries.Block4.entries 19 18 := by
  decide +kernel

theorem entry_reindex_19_19 :
    Integer.Sparse.reindex key entry_19_19 = GramEntries.Block4.entries 19 19 := by
  decide +kernel

theorem entry_reindex_19_20 :
    Integer.Sparse.reindex key entry_19_20 = GramEntries.Block4.entries 19 20 := by
  decide +kernel

theorem entry_reindex_19_21 :
    Integer.Sparse.reindex key entry_19_21 = GramEntries.Block4.entries 19 21 := by
  decide +kernel

theorem entries_reindex_19 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 19 j) = GramEntries.Block4.entries 19 j := by
  fin_cases j
  · exact entry_reindex_19_0
  · exact entry_reindex_19_1
  · exact entry_reindex_19_2
  · exact entry_reindex_19_3
  · exact entry_reindex_19_4
  · exact entry_reindex_19_5
  · exact entry_reindex_19_6
  · exact entry_reindex_19_7
  · exact entry_reindex_19_8
  · exact entry_reindex_19_9
  · exact entry_reindex_19_10
  · exact entry_reindex_19_11
  · exact entry_reindex_19_12
  · exact entry_reindex_19_13
  · exact entry_reindex_19_14
  · exact entry_reindex_19_15
  · exact entry_reindex_19_16
  · exact entry_reindex_19_17
  · exact entry_reindex_19_18
  · exact entry_reindex_19_19
  · exact entry_reindex_19_20
  · exact entry_reindex_19_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_2_0 :
    Integer.Sparse.reindex key entry_2_0 = GramEntries.Block4.entries 2 0 := by
  decide +kernel

theorem entry_reindex_2_1 :
    Integer.Sparse.reindex key entry_2_1 = GramEntries.Block4.entries 2 1 := by
  decide +kernel

theorem entry_reindex_2_2 :
    Integer.Sparse.reindex key entry_2_2 = GramEntries.Block4.entries 2 2 := by
  decide +kernel

theorem entry_reindex_2_3 :
    Integer.Sparse.reindex key entry_2_3 = GramEntries.Block4.entries 2 3 := by
  decide +kernel

theorem entry_reindex_2_4 :
    Integer.Sparse.reindex key entry_2_4 = GramEntries.Block4.entries 2 4 := by
  decide +kernel

theorem entry_reindex_2_5 :
    Integer.Sparse.reindex key entry_2_5 = GramEntries.Block4.entries 2 5 := by
  decide +kernel

theorem entry_reindex_2_6 :
    Integer.Sparse.reindex key entry_2_6 = GramEntries.Block4.entries 2 6 := by
  decide +kernel

theorem entry_reindex_2_7 :
    Integer.Sparse.reindex key entry_2_7 = GramEntries.Block4.entries 2 7 := by
  decide +kernel

theorem entry_reindex_2_8 :
    Integer.Sparse.reindex key entry_2_8 = GramEntries.Block4.entries 2 8 := by
  decide +kernel

theorem entry_reindex_2_9 :
    Integer.Sparse.reindex key entry_2_9 = GramEntries.Block4.entries 2 9 := by
  decide +kernel

theorem entry_reindex_2_10 :
    Integer.Sparse.reindex key entry_2_10 = GramEntries.Block4.entries 2 10 := by
  decide +kernel

theorem entry_reindex_2_11 :
    Integer.Sparse.reindex key entry_2_11 = GramEntries.Block4.entries 2 11 := by
  decide +kernel

theorem entry_reindex_2_12 :
    Integer.Sparse.reindex key entry_2_12 = GramEntries.Block4.entries 2 12 := by
  decide +kernel

theorem entry_reindex_2_13 :
    Integer.Sparse.reindex key entry_2_13 = GramEntries.Block4.entries 2 13 := by
  decide +kernel

theorem entry_reindex_2_14 :
    Integer.Sparse.reindex key entry_2_14 = GramEntries.Block4.entries 2 14 := by
  decide +kernel

theorem entry_reindex_2_15 :
    Integer.Sparse.reindex key entry_2_15 = GramEntries.Block4.entries 2 15 := by
  decide +kernel

theorem entry_reindex_2_16 :
    Integer.Sparse.reindex key entry_2_16 = GramEntries.Block4.entries 2 16 := by
  decide +kernel

theorem entry_reindex_2_17 :
    Integer.Sparse.reindex key entry_2_17 = GramEntries.Block4.entries 2 17 := by
  decide +kernel

theorem entry_reindex_2_18 :
    Integer.Sparse.reindex key entry_2_18 = GramEntries.Block4.entries 2 18 := by
  decide +kernel

theorem entry_reindex_2_19 :
    Integer.Sparse.reindex key entry_2_19 = GramEntries.Block4.entries 2 19 := by
  decide +kernel

theorem entry_reindex_2_20 :
    Integer.Sparse.reindex key entry_2_20 = GramEntries.Block4.entries 2 20 := by
  decide +kernel

theorem entry_reindex_2_21 :
    Integer.Sparse.reindex key entry_2_21 = GramEntries.Block4.entries 2 21 := by
  decide +kernel

theorem entries_reindex_2 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 2 j) = GramEntries.Block4.entries 2 j := by
  fin_cases j
  · exact entry_reindex_2_0
  · exact entry_reindex_2_1
  · exact entry_reindex_2_2
  · exact entry_reindex_2_3
  · exact entry_reindex_2_4
  · exact entry_reindex_2_5
  · exact entry_reindex_2_6
  · exact entry_reindex_2_7
  · exact entry_reindex_2_8
  · exact entry_reindex_2_9
  · exact entry_reindex_2_10
  · exact entry_reindex_2_11
  · exact entry_reindex_2_12
  · exact entry_reindex_2_13
  · exact entry_reindex_2_14
  · exact entry_reindex_2_15
  · exact entry_reindex_2_16
  · exact entry_reindex_2_17
  · exact entry_reindex_2_18
  · exact entry_reindex_2_19
  · exact entry_reindex_2_20
  · exact entry_reindex_2_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_20_0 :
    Integer.Sparse.reindex key entry_20_0 = GramEntries.Block4.entries 20 0 := by
  decide +kernel

theorem entry_reindex_20_1 :
    Integer.Sparse.reindex key entry_20_1 = GramEntries.Block4.entries 20 1 := by
  decide +kernel

theorem entry_reindex_20_2 :
    Integer.Sparse.reindex key entry_20_2 = GramEntries.Block4.entries 20 2 := by
  decide +kernel

theorem entry_reindex_20_3 :
    Integer.Sparse.reindex key entry_20_3 = GramEntries.Block4.entries 20 3 := by
  decide +kernel

theorem entry_reindex_20_4 :
    Integer.Sparse.reindex key entry_20_4 = GramEntries.Block4.entries 20 4 := by
  decide +kernel

theorem entry_reindex_20_5 :
    Integer.Sparse.reindex key entry_20_5 = GramEntries.Block4.entries 20 5 := by
  decide +kernel

theorem entry_reindex_20_6 :
    Integer.Sparse.reindex key entry_20_6 = GramEntries.Block4.entries 20 6 := by
  decide +kernel

theorem entry_reindex_20_7 :
    Integer.Sparse.reindex key entry_20_7 = GramEntries.Block4.entries 20 7 := by
  decide +kernel

theorem entry_reindex_20_8 :
    Integer.Sparse.reindex key entry_20_8 = GramEntries.Block4.entries 20 8 := by
  decide +kernel

theorem entry_reindex_20_9 :
    Integer.Sparse.reindex key entry_20_9 = GramEntries.Block4.entries 20 9 := by
  decide +kernel

theorem entry_reindex_20_10 :
    Integer.Sparse.reindex key entry_20_10 = GramEntries.Block4.entries 20 10 := by
  decide +kernel

theorem entry_reindex_20_11 :
    Integer.Sparse.reindex key entry_20_11 = GramEntries.Block4.entries 20 11 := by
  decide +kernel

theorem entry_reindex_20_12 :
    Integer.Sparse.reindex key entry_20_12 = GramEntries.Block4.entries 20 12 := by
  decide +kernel

theorem entry_reindex_20_13 :
    Integer.Sparse.reindex key entry_20_13 = GramEntries.Block4.entries 20 13 := by
  decide +kernel

theorem entry_reindex_20_14 :
    Integer.Sparse.reindex key entry_20_14 = GramEntries.Block4.entries 20 14 := by
  decide +kernel

theorem entry_reindex_20_15 :
    Integer.Sparse.reindex key entry_20_15 = GramEntries.Block4.entries 20 15 := by
  decide +kernel

theorem entry_reindex_20_16 :
    Integer.Sparse.reindex key entry_20_16 = GramEntries.Block4.entries 20 16 := by
  decide +kernel

theorem entry_reindex_20_17 :
    Integer.Sparse.reindex key entry_20_17 = GramEntries.Block4.entries 20 17 := by
  decide +kernel

theorem entry_reindex_20_18 :
    Integer.Sparse.reindex key entry_20_18 = GramEntries.Block4.entries 20 18 := by
  decide +kernel

theorem entry_reindex_20_19 :
    Integer.Sparse.reindex key entry_20_19 = GramEntries.Block4.entries 20 19 := by
  decide +kernel

theorem entry_reindex_20_20 :
    Integer.Sparse.reindex key entry_20_20 = GramEntries.Block4.entries 20 20 := by
  decide +kernel

theorem entry_reindex_20_21 :
    Integer.Sparse.reindex key entry_20_21 = GramEntries.Block4.entries 20 21 := by
  decide +kernel

theorem entries_reindex_20 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 20 j) = GramEntries.Block4.entries 20 j := by
  fin_cases j
  · exact entry_reindex_20_0
  · exact entry_reindex_20_1
  · exact entry_reindex_20_2
  · exact entry_reindex_20_3
  · exact entry_reindex_20_4
  · exact entry_reindex_20_5
  · exact entry_reindex_20_6
  · exact entry_reindex_20_7
  · exact entry_reindex_20_8
  · exact entry_reindex_20_9
  · exact entry_reindex_20_10
  · exact entry_reindex_20_11
  · exact entry_reindex_20_12
  · exact entry_reindex_20_13
  · exact entry_reindex_20_14
  · exact entry_reindex_20_15
  · exact entry_reindex_20_16
  · exact entry_reindex_20_17
  · exact entry_reindex_20_18
  · exact entry_reindex_20_19
  · exact entry_reindex_20_20
  · exact entry_reindex_20_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_21_0 :
    Integer.Sparse.reindex key entry_21_0 = GramEntries.Block4.entries 21 0 := by
  decide +kernel

theorem entry_reindex_21_1 :
    Integer.Sparse.reindex key entry_21_1 = GramEntries.Block4.entries 21 1 := by
  decide +kernel

theorem entry_reindex_21_2 :
    Integer.Sparse.reindex key entry_21_2 = GramEntries.Block4.entries 21 2 := by
  decide +kernel

theorem entry_reindex_21_3 :
    Integer.Sparse.reindex key entry_21_3 = GramEntries.Block4.entries 21 3 := by
  decide +kernel

theorem entry_reindex_21_4 :
    Integer.Sparse.reindex key entry_21_4 = GramEntries.Block4.entries 21 4 := by
  decide +kernel

theorem entry_reindex_21_5 :
    Integer.Sparse.reindex key entry_21_5 = GramEntries.Block4.entries 21 5 := by
  decide +kernel

theorem entry_reindex_21_6 :
    Integer.Sparse.reindex key entry_21_6 = GramEntries.Block4.entries 21 6 := by
  decide +kernel

theorem entry_reindex_21_7 :
    Integer.Sparse.reindex key entry_21_7 = GramEntries.Block4.entries 21 7 := by
  decide +kernel

theorem entry_reindex_21_8 :
    Integer.Sparse.reindex key entry_21_8 = GramEntries.Block4.entries 21 8 := by
  decide +kernel

theorem entry_reindex_21_9 :
    Integer.Sparse.reindex key entry_21_9 = GramEntries.Block4.entries 21 9 := by
  decide +kernel

theorem entry_reindex_21_10 :
    Integer.Sparse.reindex key entry_21_10 = GramEntries.Block4.entries 21 10 := by
  decide +kernel

theorem entry_reindex_21_11 :
    Integer.Sparse.reindex key entry_21_11 = GramEntries.Block4.entries 21 11 := by
  decide +kernel

theorem entry_reindex_21_12 :
    Integer.Sparse.reindex key entry_21_12 = GramEntries.Block4.entries 21 12 := by
  decide +kernel

theorem entry_reindex_21_13 :
    Integer.Sparse.reindex key entry_21_13 = GramEntries.Block4.entries 21 13 := by
  decide +kernel

theorem entry_reindex_21_14 :
    Integer.Sparse.reindex key entry_21_14 = GramEntries.Block4.entries 21 14 := by
  decide +kernel

theorem entry_reindex_21_15 :
    Integer.Sparse.reindex key entry_21_15 = GramEntries.Block4.entries 21 15 := by
  decide +kernel

theorem entry_reindex_21_16 :
    Integer.Sparse.reindex key entry_21_16 = GramEntries.Block4.entries 21 16 := by
  decide +kernel

theorem entry_reindex_21_17 :
    Integer.Sparse.reindex key entry_21_17 = GramEntries.Block4.entries 21 17 := by
  decide +kernel

theorem entry_reindex_21_18 :
    Integer.Sparse.reindex key entry_21_18 = GramEntries.Block4.entries 21 18 := by
  decide +kernel

theorem entry_reindex_21_19 :
    Integer.Sparse.reindex key entry_21_19 = GramEntries.Block4.entries 21 19 := by
  decide +kernel

theorem entry_reindex_21_20 :
    Integer.Sparse.reindex key entry_21_20 = GramEntries.Block4.entries 21 20 := by
  decide +kernel

theorem entry_reindex_21_21 :
    Integer.Sparse.reindex key entry_21_21 = GramEntries.Block4.entries 21 21 := by
  decide +kernel

theorem entries_reindex_21 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 21 j) = GramEntries.Block4.entries 21 j := by
  fin_cases j
  · exact entry_reindex_21_0
  · exact entry_reindex_21_1
  · exact entry_reindex_21_2
  · exact entry_reindex_21_3
  · exact entry_reindex_21_4
  · exact entry_reindex_21_5
  · exact entry_reindex_21_6
  · exact entry_reindex_21_7
  · exact entry_reindex_21_8
  · exact entry_reindex_21_9
  · exact entry_reindex_21_10
  · exact entry_reindex_21_11
  · exact entry_reindex_21_12
  · exact entry_reindex_21_13
  · exact entry_reindex_21_14
  · exact entry_reindex_21_15
  · exact entry_reindex_21_16
  · exact entry_reindex_21_17
  · exact entry_reindex_21_18
  · exact entry_reindex_21_19
  · exact entry_reindex_21_20
  · exact entry_reindex_21_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_3_0 :
    Integer.Sparse.reindex key entry_3_0 = GramEntries.Block4.entries 3 0 := by
  decide +kernel

theorem entry_reindex_3_1 :
    Integer.Sparse.reindex key entry_3_1 = GramEntries.Block4.entries 3 1 := by
  decide +kernel

theorem entry_reindex_3_2 :
    Integer.Sparse.reindex key entry_3_2 = GramEntries.Block4.entries 3 2 := by
  decide +kernel

theorem entry_reindex_3_3 :
    Integer.Sparse.reindex key entry_3_3 = GramEntries.Block4.entries 3 3 := by
  decide +kernel

theorem entry_reindex_3_4 :
    Integer.Sparse.reindex key entry_3_4 = GramEntries.Block4.entries 3 4 := by
  decide +kernel

theorem entry_reindex_3_5 :
    Integer.Sparse.reindex key entry_3_5 = GramEntries.Block4.entries 3 5 := by
  decide +kernel

theorem entry_reindex_3_6 :
    Integer.Sparse.reindex key entry_3_6 = GramEntries.Block4.entries 3 6 := by
  decide +kernel

theorem entry_reindex_3_7 :
    Integer.Sparse.reindex key entry_3_7 = GramEntries.Block4.entries 3 7 := by
  decide +kernel

theorem entry_reindex_3_8 :
    Integer.Sparse.reindex key entry_3_8 = GramEntries.Block4.entries 3 8 := by
  decide +kernel

theorem entry_reindex_3_9 :
    Integer.Sparse.reindex key entry_3_9 = GramEntries.Block4.entries 3 9 := by
  decide +kernel

theorem entry_reindex_3_10 :
    Integer.Sparse.reindex key entry_3_10 = GramEntries.Block4.entries 3 10 := by
  decide +kernel

theorem entry_reindex_3_11 :
    Integer.Sparse.reindex key entry_3_11 = GramEntries.Block4.entries 3 11 := by
  decide +kernel

theorem entry_reindex_3_12 :
    Integer.Sparse.reindex key entry_3_12 = GramEntries.Block4.entries 3 12 := by
  decide +kernel

theorem entry_reindex_3_13 :
    Integer.Sparse.reindex key entry_3_13 = GramEntries.Block4.entries 3 13 := by
  decide +kernel

theorem entry_reindex_3_14 :
    Integer.Sparse.reindex key entry_3_14 = GramEntries.Block4.entries 3 14 := by
  decide +kernel

theorem entry_reindex_3_15 :
    Integer.Sparse.reindex key entry_3_15 = GramEntries.Block4.entries 3 15 := by
  decide +kernel

theorem entry_reindex_3_16 :
    Integer.Sparse.reindex key entry_3_16 = GramEntries.Block4.entries 3 16 := by
  decide +kernel

theorem entry_reindex_3_17 :
    Integer.Sparse.reindex key entry_3_17 = GramEntries.Block4.entries 3 17 := by
  decide +kernel

theorem entry_reindex_3_18 :
    Integer.Sparse.reindex key entry_3_18 = GramEntries.Block4.entries 3 18 := by
  decide +kernel

theorem entry_reindex_3_19 :
    Integer.Sparse.reindex key entry_3_19 = GramEntries.Block4.entries 3 19 := by
  decide +kernel

theorem entry_reindex_3_20 :
    Integer.Sparse.reindex key entry_3_20 = GramEntries.Block4.entries 3 20 := by
  decide +kernel

theorem entry_reindex_3_21 :
    Integer.Sparse.reindex key entry_3_21 = GramEntries.Block4.entries 3 21 := by
  decide +kernel

theorem entries_reindex_3 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 3 j) = GramEntries.Block4.entries 3 j := by
  fin_cases j
  · exact entry_reindex_3_0
  · exact entry_reindex_3_1
  · exact entry_reindex_3_2
  · exact entry_reindex_3_3
  · exact entry_reindex_3_4
  · exact entry_reindex_3_5
  · exact entry_reindex_3_6
  · exact entry_reindex_3_7
  · exact entry_reindex_3_8
  · exact entry_reindex_3_9
  · exact entry_reindex_3_10
  · exact entry_reindex_3_11
  · exact entry_reindex_3_12
  · exact entry_reindex_3_13
  · exact entry_reindex_3_14
  · exact entry_reindex_3_15
  · exact entry_reindex_3_16
  · exact entry_reindex_3_17
  · exact entry_reindex_3_18
  · exact entry_reindex_3_19
  · exact entry_reindex_3_20
  · exact entry_reindex_3_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_4_0 :
    Integer.Sparse.reindex key entry_4_0 = GramEntries.Block4.entries 4 0 := by
  decide +kernel

theorem entry_reindex_4_1 :
    Integer.Sparse.reindex key entry_4_1 = GramEntries.Block4.entries 4 1 := by
  decide +kernel

theorem entry_reindex_4_2 :
    Integer.Sparse.reindex key entry_4_2 = GramEntries.Block4.entries 4 2 := by
  decide +kernel

theorem entry_reindex_4_3 :
    Integer.Sparse.reindex key entry_4_3 = GramEntries.Block4.entries 4 3 := by
  decide +kernel

theorem entry_reindex_4_4 :
    Integer.Sparse.reindex key entry_4_4 = GramEntries.Block4.entries 4 4 := by
  decide +kernel

theorem entry_reindex_4_5 :
    Integer.Sparse.reindex key entry_4_5 = GramEntries.Block4.entries 4 5 := by
  decide +kernel

theorem entry_reindex_4_6 :
    Integer.Sparse.reindex key entry_4_6 = GramEntries.Block4.entries 4 6 := by
  decide +kernel

theorem entry_reindex_4_7 :
    Integer.Sparse.reindex key entry_4_7 = GramEntries.Block4.entries 4 7 := by
  decide +kernel

theorem entry_reindex_4_8 :
    Integer.Sparse.reindex key entry_4_8 = GramEntries.Block4.entries 4 8 := by
  decide +kernel

theorem entry_reindex_4_9 :
    Integer.Sparse.reindex key entry_4_9 = GramEntries.Block4.entries 4 9 := by
  decide +kernel

theorem entry_reindex_4_10 :
    Integer.Sparse.reindex key entry_4_10 = GramEntries.Block4.entries 4 10 := by
  decide +kernel

theorem entry_reindex_4_11 :
    Integer.Sparse.reindex key entry_4_11 = GramEntries.Block4.entries 4 11 := by
  decide +kernel

theorem entry_reindex_4_12 :
    Integer.Sparse.reindex key entry_4_12 = GramEntries.Block4.entries 4 12 := by
  decide +kernel

theorem entry_reindex_4_13 :
    Integer.Sparse.reindex key entry_4_13 = GramEntries.Block4.entries 4 13 := by
  decide +kernel

theorem entry_reindex_4_14 :
    Integer.Sparse.reindex key entry_4_14 = GramEntries.Block4.entries 4 14 := by
  decide +kernel

theorem entry_reindex_4_15 :
    Integer.Sparse.reindex key entry_4_15 = GramEntries.Block4.entries 4 15 := by
  decide +kernel

theorem entry_reindex_4_16 :
    Integer.Sparse.reindex key entry_4_16 = GramEntries.Block4.entries 4 16 := by
  decide +kernel

theorem entry_reindex_4_17 :
    Integer.Sparse.reindex key entry_4_17 = GramEntries.Block4.entries 4 17 := by
  decide +kernel

theorem entry_reindex_4_18 :
    Integer.Sparse.reindex key entry_4_18 = GramEntries.Block4.entries 4 18 := by
  decide +kernel

theorem entry_reindex_4_19 :
    Integer.Sparse.reindex key entry_4_19 = GramEntries.Block4.entries 4 19 := by
  decide +kernel

theorem entry_reindex_4_20 :
    Integer.Sparse.reindex key entry_4_20 = GramEntries.Block4.entries 4 20 := by
  decide +kernel

theorem entry_reindex_4_21 :
    Integer.Sparse.reindex key entry_4_21 = GramEntries.Block4.entries 4 21 := by
  decide +kernel

theorem entries_reindex_4 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 4 j) = GramEntries.Block4.entries 4 j := by
  fin_cases j
  · exact entry_reindex_4_0
  · exact entry_reindex_4_1
  · exact entry_reindex_4_2
  · exact entry_reindex_4_3
  · exact entry_reindex_4_4
  · exact entry_reindex_4_5
  · exact entry_reindex_4_6
  · exact entry_reindex_4_7
  · exact entry_reindex_4_8
  · exact entry_reindex_4_9
  · exact entry_reindex_4_10
  · exact entry_reindex_4_11
  · exact entry_reindex_4_12
  · exact entry_reindex_4_13
  · exact entry_reindex_4_14
  · exact entry_reindex_4_15
  · exact entry_reindex_4_16
  · exact entry_reindex_4_17
  · exact entry_reindex_4_18
  · exact entry_reindex_4_19
  · exact entry_reindex_4_20
  · exact entry_reindex_4_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_5_0 :
    Integer.Sparse.reindex key entry_5_0 = GramEntries.Block4.entries 5 0 := by
  decide +kernel

theorem entry_reindex_5_1 :
    Integer.Sparse.reindex key entry_5_1 = GramEntries.Block4.entries 5 1 := by
  decide +kernel

theorem entry_reindex_5_2 :
    Integer.Sparse.reindex key entry_5_2 = GramEntries.Block4.entries 5 2 := by
  decide +kernel

theorem entry_reindex_5_3 :
    Integer.Sparse.reindex key entry_5_3 = GramEntries.Block4.entries 5 3 := by
  decide +kernel

theorem entry_reindex_5_4 :
    Integer.Sparse.reindex key entry_5_4 = GramEntries.Block4.entries 5 4 := by
  decide +kernel

theorem entry_reindex_5_5 :
    Integer.Sparse.reindex key entry_5_5 = GramEntries.Block4.entries 5 5 := by
  decide +kernel

theorem entry_reindex_5_6 :
    Integer.Sparse.reindex key entry_5_6 = GramEntries.Block4.entries 5 6 := by
  decide +kernel

theorem entry_reindex_5_7 :
    Integer.Sparse.reindex key entry_5_7 = GramEntries.Block4.entries 5 7 := by
  decide +kernel

theorem entry_reindex_5_8 :
    Integer.Sparse.reindex key entry_5_8 = GramEntries.Block4.entries 5 8 := by
  decide +kernel

theorem entry_reindex_5_9 :
    Integer.Sparse.reindex key entry_5_9 = GramEntries.Block4.entries 5 9 := by
  decide +kernel

theorem entry_reindex_5_10 :
    Integer.Sparse.reindex key entry_5_10 = GramEntries.Block4.entries 5 10 := by
  decide +kernel

theorem entry_reindex_5_11 :
    Integer.Sparse.reindex key entry_5_11 = GramEntries.Block4.entries 5 11 := by
  decide +kernel

theorem entry_reindex_5_12 :
    Integer.Sparse.reindex key entry_5_12 = GramEntries.Block4.entries 5 12 := by
  decide +kernel

theorem entry_reindex_5_13 :
    Integer.Sparse.reindex key entry_5_13 = GramEntries.Block4.entries 5 13 := by
  decide +kernel

theorem entry_reindex_5_14 :
    Integer.Sparse.reindex key entry_5_14 = GramEntries.Block4.entries 5 14 := by
  decide +kernel

theorem entry_reindex_5_15 :
    Integer.Sparse.reindex key entry_5_15 = GramEntries.Block4.entries 5 15 := by
  decide +kernel

theorem entry_reindex_5_16 :
    Integer.Sparse.reindex key entry_5_16 = GramEntries.Block4.entries 5 16 := by
  decide +kernel

theorem entry_reindex_5_17 :
    Integer.Sparse.reindex key entry_5_17 = GramEntries.Block4.entries 5 17 := by
  decide +kernel

theorem entry_reindex_5_18 :
    Integer.Sparse.reindex key entry_5_18 = GramEntries.Block4.entries 5 18 := by
  decide +kernel

theorem entry_reindex_5_19 :
    Integer.Sparse.reindex key entry_5_19 = GramEntries.Block4.entries 5 19 := by
  decide +kernel

theorem entry_reindex_5_20 :
    Integer.Sparse.reindex key entry_5_20 = GramEntries.Block4.entries 5 20 := by
  decide +kernel

theorem entry_reindex_5_21 :
    Integer.Sparse.reindex key entry_5_21 = GramEntries.Block4.entries 5 21 := by
  decide +kernel

theorem entries_reindex_5 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 5 j) = GramEntries.Block4.entries 5 j := by
  fin_cases j
  · exact entry_reindex_5_0
  · exact entry_reindex_5_1
  · exact entry_reindex_5_2
  · exact entry_reindex_5_3
  · exact entry_reindex_5_4
  · exact entry_reindex_5_5
  · exact entry_reindex_5_6
  · exact entry_reindex_5_7
  · exact entry_reindex_5_8
  · exact entry_reindex_5_9
  · exact entry_reindex_5_10
  · exact entry_reindex_5_11
  · exact entry_reindex_5_12
  · exact entry_reindex_5_13
  · exact entry_reindex_5_14
  · exact entry_reindex_5_15
  · exact entry_reindex_5_16
  · exact entry_reindex_5_17
  · exact entry_reindex_5_18
  · exact entry_reindex_5_19
  · exact entry_reindex_5_20
  · exact entry_reindex_5_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_7_0 :
    Integer.Sparse.reindex key entry_7_0 = GramEntries.Block4.entries 7 0 := by
  decide +kernel

theorem entry_reindex_7_1 :
    Integer.Sparse.reindex key entry_7_1 = GramEntries.Block4.entries 7 1 := by
  decide +kernel

theorem entry_reindex_7_2 :
    Integer.Sparse.reindex key entry_7_2 = GramEntries.Block4.entries 7 2 := by
  decide +kernel

theorem entry_reindex_7_3 :
    Integer.Sparse.reindex key entry_7_3 = GramEntries.Block4.entries 7 3 := by
  decide +kernel

theorem entry_reindex_7_4 :
    Integer.Sparse.reindex key entry_7_4 = GramEntries.Block4.entries 7 4 := by
  decide +kernel

theorem entry_reindex_7_5 :
    Integer.Sparse.reindex key entry_7_5 = GramEntries.Block4.entries 7 5 := by
  decide +kernel

theorem entry_reindex_7_6 :
    Integer.Sparse.reindex key entry_7_6 = GramEntries.Block4.entries 7 6 := by
  decide +kernel

theorem entry_reindex_7_7 :
    Integer.Sparse.reindex key entry_7_7 = GramEntries.Block4.entries 7 7 := by
  decide +kernel

theorem entry_reindex_7_8 :
    Integer.Sparse.reindex key entry_7_8 = GramEntries.Block4.entries 7 8 := by
  decide +kernel

theorem entry_reindex_7_9 :
    Integer.Sparse.reindex key entry_7_9 = GramEntries.Block4.entries 7 9 := by
  decide +kernel

theorem entry_reindex_7_10 :
    Integer.Sparse.reindex key entry_7_10 = GramEntries.Block4.entries 7 10 := by
  decide +kernel

theorem entry_reindex_7_11 :
    Integer.Sparse.reindex key entry_7_11 = GramEntries.Block4.entries 7 11 := by
  decide +kernel

theorem entry_reindex_7_12 :
    Integer.Sparse.reindex key entry_7_12 = GramEntries.Block4.entries 7 12 := by
  decide +kernel

theorem entry_reindex_7_13 :
    Integer.Sparse.reindex key entry_7_13 = GramEntries.Block4.entries 7 13 := by
  decide +kernel

theorem entry_reindex_7_14 :
    Integer.Sparse.reindex key entry_7_14 = GramEntries.Block4.entries 7 14 := by
  decide +kernel

theorem entry_reindex_7_15 :
    Integer.Sparse.reindex key entry_7_15 = GramEntries.Block4.entries 7 15 := by
  decide +kernel

theorem entry_reindex_7_16 :
    Integer.Sparse.reindex key entry_7_16 = GramEntries.Block4.entries 7 16 := by
  decide +kernel

theorem entry_reindex_7_17 :
    Integer.Sparse.reindex key entry_7_17 = GramEntries.Block4.entries 7 17 := by
  decide +kernel

theorem entry_reindex_7_18 :
    Integer.Sparse.reindex key entry_7_18 = GramEntries.Block4.entries 7 18 := by
  decide +kernel

theorem entry_reindex_7_19 :
    Integer.Sparse.reindex key entry_7_19 = GramEntries.Block4.entries 7 19 := by
  decide +kernel

theorem entry_reindex_7_20 :
    Integer.Sparse.reindex key entry_7_20 = GramEntries.Block4.entries 7 20 := by
  decide +kernel

theorem entry_reindex_7_21 :
    Integer.Sparse.reindex key entry_7_21 = GramEntries.Block4.entries 7 21 := by
  decide +kernel

theorem entries_reindex_7 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 7 j) = GramEntries.Block4.entries 7 j := by
  fin_cases j
  · exact entry_reindex_7_0
  · exact entry_reindex_7_1
  · exact entry_reindex_7_2
  · exact entry_reindex_7_3
  · exact entry_reindex_7_4
  · exact entry_reindex_7_5
  · exact entry_reindex_7_6
  · exact entry_reindex_7_7
  · exact entry_reindex_7_8
  · exact entry_reindex_7_9
  · exact entry_reindex_7_10
  · exact entry_reindex_7_11
  · exact entry_reindex_7_12
  · exact entry_reindex_7_13
  · exact entry_reindex_7_14
  · exact entry_reindex_7_15
  · exact entry_reindex_7_16
  · exact entry_reindex_7_17
  · exact entry_reindex_7_18
  · exact entry_reindex_7_19
  · exact entry_reindex_7_20
  · exact entry_reindex_7_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_8_0 :
    Integer.Sparse.reindex key entry_8_0 = GramEntries.Block4.entries 8 0 := by
  decide +kernel

theorem entry_reindex_8_1 :
    Integer.Sparse.reindex key entry_8_1 = GramEntries.Block4.entries 8 1 := by
  decide +kernel

theorem entry_reindex_8_2 :
    Integer.Sparse.reindex key entry_8_2 = GramEntries.Block4.entries 8 2 := by
  decide +kernel

theorem entry_reindex_8_3 :
    Integer.Sparse.reindex key entry_8_3 = GramEntries.Block4.entries 8 3 := by
  decide +kernel

theorem entry_reindex_8_4 :
    Integer.Sparse.reindex key entry_8_4 = GramEntries.Block4.entries 8 4 := by
  decide +kernel

theorem entry_reindex_8_5 :
    Integer.Sparse.reindex key entry_8_5 = GramEntries.Block4.entries 8 5 := by
  decide +kernel

theorem entry_reindex_8_6 :
    Integer.Sparse.reindex key entry_8_6 = GramEntries.Block4.entries 8 6 := by
  decide +kernel

theorem entry_reindex_8_7 :
    Integer.Sparse.reindex key entry_8_7 = GramEntries.Block4.entries 8 7 := by
  decide +kernel

theorem entry_reindex_8_8 :
    Integer.Sparse.reindex key entry_8_8 = GramEntries.Block4.entries 8 8 := by
  decide +kernel

theorem entry_reindex_8_9 :
    Integer.Sparse.reindex key entry_8_9 = GramEntries.Block4.entries 8 9 := by
  decide +kernel

theorem entry_reindex_8_10 :
    Integer.Sparse.reindex key entry_8_10 = GramEntries.Block4.entries 8 10 := by
  decide +kernel

theorem entry_reindex_8_11 :
    Integer.Sparse.reindex key entry_8_11 = GramEntries.Block4.entries 8 11 := by
  decide +kernel

theorem entry_reindex_8_12 :
    Integer.Sparse.reindex key entry_8_12 = GramEntries.Block4.entries 8 12 := by
  decide +kernel

theorem entry_reindex_8_13 :
    Integer.Sparse.reindex key entry_8_13 = GramEntries.Block4.entries 8 13 := by
  decide +kernel

theorem entry_reindex_8_14 :
    Integer.Sparse.reindex key entry_8_14 = GramEntries.Block4.entries 8 14 := by
  decide +kernel

theorem entry_reindex_8_15 :
    Integer.Sparse.reindex key entry_8_15 = GramEntries.Block4.entries 8 15 := by
  decide +kernel

theorem entry_reindex_8_16 :
    Integer.Sparse.reindex key entry_8_16 = GramEntries.Block4.entries 8 16 := by
  decide +kernel

theorem entry_reindex_8_17 :
    Integer.Sparse.reindex key entry_8_17 = GramEntries.Block4.entries 8 17 := by
  decide +kernel

theorem entry_reindex_8_18 :
    Integer.Sparse.reindex key entry_8_18 = GramEntries.Block4.entries 8 18 := by
  decide +kernel

theorem entry_reindex_8_19 :
    Integer.Sparse.reindex key entry_8_19 = GramEntries.Block4.entries 8 19 := by
  decide +kernel

theorem entry_reindex_8_20 :
    Integer.Sparse.reindex key entry_8_20 = GramEntries.Block4.entries 8 20 := by
  decide +kernel

theorem entry_reindex_8_21 :
    Integer.Sparse.reindex key entry_8_21 = GramEntries.Block4.entries 8 21 := by
  decide +kernel

theorem entries_reindex_8 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 8 j) = GramEntries.Block4.entries 8 j := by
  fin_cases j
  · exact entry_reindex_8_0
  · exact entry_reindex_8_1
  · exact entry_reindex_8_2
  · exact entry_reindex_8_3
  · exact entry_reindex_8_4
  · exact entry_reindex_8_5
  · exact entry_reindex_8_6
  · exact entry_reindex_8_7
  · exact entry_reindex_8_8
  · exact entry_reindex_8_9
  · exact entry_reindex_8_10
  · exact entry_reindex_8_11
  · exact entry_reindex_8_12
  · exact entry_reindex_8_13
  · exact entry_reindex_8_14
  · exact entry_reindex_8_15
  · exact entry_reindex_8_16
  · exact entry_reindex_8_17
  · exact entry_reindex_8_18
  · exact entry_reindex_8_19
  · exact entry_reindex_8_20
  · exact entry_reindex_8_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entry_reindex_9_0 :
    Integer.Sparse.reindex key entry_9_0 = GramEntries.Block4.entries 9 0 := by
  decide +kernel

theorem entry_reindex_9_1 :
    Integer.Sparse.reindex key entry_9_1 = GramEntries.Block4.entries 9 1 := by
  decide +kernel

theorem entry_reindex_9_2 :
    Integer.Sparse.reindex key entry_9_2 = GramEntries.Block4.entries 9 2 := by
  decide +kernel

theorem entry_reindex_9_3 :
    Integer.Sparse.reindex key entry_9_3 = GramEntries.Block4.entries 9 3 := by
  decide +kernel

theorem entry_reindex_9_4 :
    Integer.Sparse.reindex key entry_9_4 = GramEntries.Block4.entries 9 4 := by
  decide +kernel

theorem entry_reindex_9_5 :
    Integer.Sparse.reindex key entry_9_5 = GramEntries.Block4.entries 9 5 := by
  decide +kernel

theorem entry_reindex_9_6 :
    Integer.Sparse.reindex key entry_9_6 = GramEntries.Block4.entries 9 6 := by
  decide +kernel

theorem entry_reindex_9_7 :
    Integer.Sparse.reindex key entry_9_7 = GramEntries.Block4.entries 9 7 := by
  decide +kernel

theorem entry_reindex_9_8 :
    Integer.Sparse.reindex key entry_9_8 = GramEntries.Block4.entries 9 8 := by
  decide +kernel

theorem entry_reindex_9_9 :
    Integer.Sparse.reindex key entry_9_9 = GramEntries.Block4.entries 9 9 := by
  decide +kernel

theorem entry_reindex_9_10 :
    Integer.Sparse.reindex key entry_9_10 = GramEntries.Block4.entries 9 10 := by
  decide +kernel

theorem entry_reindex_9_11 :
    Integer.Sparse.reindex key entry_9_11 = GramEntries.Block4.entries 9 11 := by
  decide +kernel

theorem entry_reindex_9_12 :
    Integer.Sparse.reindex key entry_9_12 = GramEntries.Block4.entries 9 12 := by
  decide +kernel

theorem entry_reindex_9_13 :
    Integer.Sparse.reindex key entry_9_13 = GramEntries.Block4.entries 9 13 := by
  decide +kernel

theorem entry_reindex_9_14 :
    Integer.Sparse.reindex key entry_9_14 = GramEntries.Block4.entries 9 14 := by
  decide +kernel

theorem entry_reindex_9_15 :
    Integer.Sparse.reindex key entry_9_15 = GramEntries.Block4.entries 9 15 := by
  decide +kernel

theorem entry_reindex_9_16 :
    Integer.Sparse.reindex key entry_9_16 = GramEntries.Block4.entries 9 16 := by
  decide +kernel

theorem entry_reindex_9_17 :
    Integer.Sparse.reindex key entry_9_17 = GramEntries.Block4.entries 9 17 := by
  decide +kernel

theorem entry_reindex_9_18 :
    Integer.Sparse.reindex key entry_9_18 = GramEntries.Block4.entries 9 18 := by
  decide +kernel

theorem entry_reindex_9_19 :
    Integer.Sparse.reindex key entry_9_19 = GramEntries.Block4.entries 9 19 := by
  decide +kernel

theorem entry_reindex_9_20 :
    Integer.Sparse.reindex key entry_9_20 = GramEntries.Block4.entries 9 20 := by
  decide +kernel

theorem entry_reindex_9_21 :
    Integer.Sparse.reindex key entry_9_21 = GramEntries.Block4.entries 9 21 := by
  decide +kernel

theorem entries_reindex_9 (j : Fin 22) :
    Integer.Sparse.reindex key (entries 9 j) = GramEntries.Block4.entries 9 j := by
  fin_cases j
  · exact entry_reindex_9_0
  · exact entry_reindex_9_1
  · exact entry_reindex_9_2
  · exact entry_reindex_9_3
  · exact entry_reindex_9_4
  · exact entry_reindex_9_5
  · exact entry_reindex_9_6
  · exact entry_reindex_9_7
  · exact entry_reindex_9_8
  · exact entry_reindex_9_9
  · exact entry_reindex_9_10
  · exact entry_reindex_9_11
  · exact entry_reindex_9_12
  · exact entry_reindex_9_13
  · exact entry_reindex_9_14
  · exact entry_reindex_9_15
  · exact entry_reindex_9_16
  · exact entry_reindex_9_17
  · exact entry_reindex_9_18
  · exact entry_reindex_9_19
  · exact entry_reindex_9_20
  · exact entry_reindex_9_21

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Reindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block4

theorem entries_reindex (i j : Fin 22) :
    Integer.Sparse.reindex key (entries i j) = GramEntries.Block4.entries i j := by
  fin_cases i
  · exact entries_reindex_0 j
  · exact entries_reindex_1 j
  · exact entries_reindex_2 j
  · exact entries_reindex_3 j
  · exact entries_reindex_4 j
  · exact entries_reindex_5 j
  · exact entries_reindex_6_e j
  · exact entries_reindex_7 j
  · exact entries_reindex_8 j
  · exact entries_reindex_9 j
  · exact entries_reindex_10 j
  · exact entries_reindex_11 j
  · exact entries_reindex_12 j
  · exact entries_reindex_13_e j
  · exact entries_reindex_14 j
  · exact entries_reindex_15 j
  · exact entries_reindex_16_e j
  · exact entries_reindex_17 j
  · exact entries_reindex_18 j
  · exact entries_reindex_19 j
  · exact entries_reindex_20 j
  · exact entries_reindex_21 j

end MUB6.Certificate.GramAssembly.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramEntries_Block4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block4

theorem entryEval (i j : Fin 22) (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (entries i j) (GramNormalization.eval B) =
      (GramFunctions.Block4.forms i).mixedGram (GramFunctions.Block4.forms j) B := by
  fin_cases i
  · exact entryEvalRow0_e j B hB
  · exact entryEvalRow1_e j B hB
  · exact entryEvalRow2_e j B hB
  · exact entryEvalRow3_e j B hB
  · exact entryEvalRow4_e j B hB
  · exact entryEvalRow5_e j B hB
  · exact entryEvalRow6_e j B hB
  · exact entryEvalRow7_e j B hB
  · exact entryEvalRow8_e j B hB
  · exact entryEvalRow9_e j B hB
  · exact entryEvalRow10_e j B hB
  · exact entryEvalRow11_e j B hB
  · exact entryEvalRow12_e j B hB
  · exact entryEvalRow13_e j B hB
  · exact entryEvalRow14_e j B hB
  · exact entryEvalRow15_e j B hB
  · exact entryEvalRow16_e j B hB
  · exact entryEvalRow17_e j B hB
  · exact entryEvalRow18_e j B hB
  · exact entryEvalRow19_e j B hB
  · exact entryEvalRow20_e j B hB
  · exact entryEvalRow21_e j B hB

end MUB6.Certificate.GramEntries.Block4

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block4Semantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6.Certificate.GramAssembly.Block4

theorem indexed_entry_eval_e_oai (i j : Fin 22) (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (entries i j) (fun k => GramNormalization.eval B (key k)) =
      (GramFunctions.Block4.forms i).mixedGram (GramFunctions.Block4.forms j) B := by
  have he := Integer.Sparse.eval_reindex key (entries i j) (GramNormalization.eval B)
  rw [entries_reindex] at he
  exact he.symm.trans (GramEntries.Block4.entryEval i j B hB)

end MUB6.Certificate.GramAssembly.Block4

end

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramAssembly.Block4.indexed_entry_eval_e_oai := @OAI.MUB6.Certificate.GramAssembly.Block4.indexed_entry_eval_e_oai
