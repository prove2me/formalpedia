-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.bTable_contains_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T17:01:14.966557+00:00
-- url     : https://prove2.me/submissions/23d15270-50a1-4355-8392-b2ffc046fb05

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031
import Theorems.hex_5e.hex_af.Thm_OAI_SharpPlanar_IntegerAlpha_b0_0_contains_e
import Theorems.hex_e0.hex_ba.Thm_OAI_SharpPlanar_IntegerAlpha_b0_1_contains_e
import Theorems.hex_56.hex_35.Thm_OAI_SharpPlanar_IntegerAlpha_b0_2_contains_e
import Theorems.hex_2d.hex_38.Thm_OAI_SharpPlanar_IntegerAlpha_b0_3_contains_e
import Theorems.hex_fb.hex_f0.Thm_OAI_SharpPlanar_IntegerAlpha_b0_4_contains_e
import Theorems.hex_e9.hex_7d.Thm_OAI_SharpPlanar_IntegerAlpha_b0_5_contains_e
import Theorems.hex_b4.hex_51.Thm_OAI_SharpPlanar_IntegerAlpha_b10_0_contains_e
import Theorems.hex_65.hex_dc.Thm_OAI_SharpPlanar_IntegerAlpha_b10_1_contains_e
import Theorems.hex_4e.hex_94.Thm_OAI_SharpPlanar_IntegerAlpha_b10_2_contains_e
import Theorems.hex_d5.hex_4e.Thm_OAI_SharpPlanar_IntegerAlpha_b10_3_contains_e
import Theorems.hex_4b.hex_90.Thm_OAI_SharpPlanar_IntegerAlpha_b10_4_contains_e
import Theorems.hex_72.hex_ba.Thm_OAI_SharpPlanar_IntegerAlpha_b10_5_contains_e
import Theorems.hex_bb.hex_bf.Thm_OAI_SharpPlanar_IntegerAlpha_b11_0_contains_e
import Theorems.hex_ef.hex_68.Thm_OAI_SharpPlanar_IntegerAlpha_b11_1_contains_e
import Theorems.hex_cf.hex_98.Thm_OAI_SharpPlanar_IntegerAlpha_b11_2_contains_e
import Theorems.hex_60.hex_7b.Thm_OAI_SharpPlanar_IntegerAlpha_b11_3_contains_e
import Theorems.hex_1a.hex_b8.Thm_OAI_SharpPlanar_IntegerAlpha_b11_4_contains_e
import Theorems.hex_06.hex_01.Thm_OAI_SharpPlanar_IntegerAlpha_b11_5_contains_e
import Theorems.hex_b9.hex_87.Thm_OAI_SharpPlanar_IntegerAlpha_b1_0_contains_e
import Theorems.hex_04.hex_f5.Thm_OAI_SharpPlanar_IntegerAlpha_b1_1_contains_e
import Theorems.hex_c1.hex_fe.Thm_OAI_SharpPlanar_IntegerAlpha_b1_2_contains_e
import Theorems.hex_4d.hex_6e.Thm_OAI_SharpPlanar_IntegerAlpha_b1_3_contains_e
import Theorems.hex_ed.hex_88.Thm_OAI_SharpPlanar_IntegerAlpha_b1_4_contains_e
import Theorems.hex_1a.hex_7f.Thm_OAI_SharpPlanar_IntegerAlpha_b1_5_contains_e
import Theorems.hex_93.hex_81.Thm_OAI_SharpPlanar_IntegerAlpha_b2_0_contains_e
import Theorems.hex_df.hex_03.Thm_OAI_SharpPlanar_IntegerAlpha_b2_1_contains_e
import Theorems.hex_4a.hex_9e.Thm_OAI_SharpPlanar_IntegerAlpha_b2_2_contains_e
import Theorems.hex_5e.hex_d5.Thm_OAI_SharpPlanar_IntegerAlpha_b2_3_contains_e
import Theorems.hex_53.hex_56.Thm_OAI_SharpPlanar_IntegerAlpha_b2_4_contains_e
import Theorems.hex_9a.hex_08.Thm_OAI_SharpPlanar_IntegerAlpha_b2_5_contains_e
import Theorems.hex_fa.hex_7d.Thm_OAI_SharpPlanar_IntegerAlpha_b3_0_contains_e
import Theorems.hex_ea.hex_a8.Thm_OAI_SharpPlanar_IntegerAlpha_b3_1_contains_e
import Theorems.hex_01.hex_13.Thm_OAI_SharpPlanar_IntegerAlpha_b3_2_contains_e
import Theorems.hex_54.hex_d6.Thm_OAI_SharpPlanar_IntegerAlpha_b3_3_contains_e
import Theorems.hex_8a.hex_c5.Thm_OAI_SharpPlanar_IntegerAlpha_b3_4_contains_e
import Theorems.hex_08.hex_34.Thm_OAI_SharpPlanar_IntegerAlpha_b3_5_contains_e
import Theorems.hex_a7.hex_83.Thm_OAI_SharpPlanar_IntegerAlpha_b4_0_contains_e
import Theorems.hex_9d.hex_56.Thm_OAI_SharpPlanar_IntegerAlpha_b4_1_contains_e
import Theorems.hex_90.hex_53.Thm_OAI_SharpPlanar_IntegerAlpha_b4_2_contains_e
import Theorems.hex_94.hex_18.Thm_OAI_SharpPlanar_IntegerAlpha_b4_3_contains_e
import Theorems.hex_e3.hex_d5.Thm_OAI_SharpPlanar_IntegerAlpha_b4_4_contains_e
import Theorems.hex_f8.hex_f0.Thm_OAI_SharpPlanar_IntegerAlpha_b4_5_contains_e
import Theorems.hex_0a.hex_3c.Thm_OAI_SharpPlanar_IntegerAlpha_b5_0_contains_e
import Theorems.hex_19.hex_bf.Thm_OAI_SharpPlanar_IntegerAlpha_b5_1_contains_e
import Theorems.hex_26.hex_7e.Thm_OAI_SharpPlanar_IntegerAlpha_b5_2_contains_e
import Theorems.hex_db.hex_c4.Thm_OAI_SharpPlanar_IntegerAlpha_b5_3_contains_e
import Theorems.hex_01.hex_05.Thm_OAI_SharpPlanar_IntegerAlpha_b5_4_contains_e
import Theorems.hex_84.hex_11.Thm_OAI_SharpPlanar_IntegerAlpha_b5_5_contains_e
import Theorems.hex_4c.hex_76.Thm_OAI_SharpPlanar_IntegerAlpha_b6_0_contains_e
import Theorems.hex_03.hex_94.Thm_OAI_SharpPlanar_IntegerAlpha_b6_1_contains_e
import Theorems.hex_f3.hex_be.Thm_OAI_SharpPlanar_IntegerAlpha_b6_2_contains_e
import Theorems.hex_f1.hex_85.Thm_OAI_SharpPlanar_IntegerAlpha_b6_3_contains_e
import Theorems.hex_71.hex_c4.Thm_OAI_SharpPlanar_IntegerAlpha_b6_4_contains_e
import Theorems.hex_d7.hex_88.Thm_OAI_SharpPlanar_IntegerAlpha_b6_5_contains_e
import Theorems.hex_37.hex_72.Thm_OAI_SharpPlanar_IntegerAlpha_b7_0_contains_e
import Theorems.hex_14.hex_0e.Thm_OAI_SharpPlanar_IntegerAlpha_b7_1_contains_e
import Theorems.hex_65.hex_63.Thm_OAI_SharpPlanar_IntegerAlpha_b7_2_contains_e
import Theorems.hex_08.hex_83.Thm_OAI_SharpPlanar_IntegerAlpha_b7_3_contains_e
import Theorems.hex_b4.hex_8b.Thm_OAI_SharpPlanar_IntegerAlpha_b7_4_contains_e
import Theorems.hex_1a.hex_3f.Thm_OAI_SharpPlanar_IntegerAlpha_b7_5_contains_e
import Theorems.hex_3d.hex_55.Thm_OAI_SharpPlanar_IntegerAlpha_b8_0_contains_e
import Theorems.hex_62.hex_91.Thm_OAI_SharpPlanar_IntegerAlpha_b8_1_contains_e
import Theorems.hex_0e.hex_a8.Thm_OAI_SharpPlanar_IntegerAlpha_b8_2_contains_e
import Theorems.hex_3e.hex_ec.Thm_OAI_SharpPlanar_IntegerAlpha_b8_3_contains_e
import Theorems.hex_88.hex_33.Thm_OAI_SharpPlanar_IntegerAlpha_b8_4_contains_e
import Theorems.hex_9b.hex_f9.Thm_OAI_SharpPlanar_IntegerAlpha_b8_5_contains_e
import Theorems.hex_36.hex_67.Thm_OAI_SharpPlanar_IntegerAlpha_b9_0_contains_e
import Theorems.hex_dd.hex_fb.Thm_OAI_SharpPlanar_IntegerAlpha_b9_1_contains_e
import Theorems.hex_4c.hex_42.Thm_OAI_SharpPlanar_IntegerAlpha_b9_2_contains_e
import Theorems.hex_78.hex_a8.Thm_OAI_SharpPlanar_IntegerAlpha_b9_3_contains_e
import Theorems.hex_7c.hex_b2.Thm_OAI_SharpPlanar_IntegerAlpha_b9_4_contains_e
import Theorems.hex_71.hex_74.Thm_OAI_SharpPlanar_IntegerAlpha_b9_5_contains_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bRow0_contains (j : Fin 6) : (bRow0 j).Contains (basisBeta 0 j.val) := by
  fin_cases j
  · exact b0_0_contains_e
  · exact b0_1_contains_e
  · exact b0_2_contains_e
  · exact b0_3_contains_e
  · exact b0_4_contains_e
  · exact b0_5_contains_e
lemma bRow1_contains (j : Fin 6) : (bRow1 j).Contains (basisBeta 1 j.val) := by
  fin_cases j
  · exact b1_0_contains_e
  · exact b1_1_contains_e
  · exact b1_2_contains_e
  · exact b1_3_contains_e
  · exact b1_4_contains_e
  · exact b1_5_contains_e
lemma bRow2_contains (j : Fin 6) : (bRow2 j).Contains (basisBeta 2 j.val) := by
  fin_cases j
  · exact b2_0_contains_e
  · exact b2_1_contains_e
  · exact b2_2_contains_e
  · exact b2_3_contains_e
  · exact b2_4_contains_e
  · exact b2_5_contains_e
lemma bRow3_contains (j : Fin 6) : (bRow3 j).Contains (basisBeta 3 j.val) := by
  fin_cases j
  · exact b3_0_contains_e
  · exact b3_1_contains_e
  · exact b3_2_contains_e
  · exact b3_3_contains_e
  · exact b3_4_contains_e
  · exact b3_5_contains_e
lemma bRow4_contains (j : Fin 6) : (bRow4 j).Contains (basisBeta 4 j.val) := by
  fin_cases j
  · exact b4_0_contains_e
  · exact b4_1_contains_e
  · exact b4_2_contains_e
  · exact b4_3_contains_e
  · exact b4_4_contains_e
  · exact b4_5_contains_e
lemma bRow5_contains (j : Fin 6) : (bRow5 j).Contains (basisBeta 5 j.val) := by
  fin_cases j
  · exact b5_0_contains_e
  · exact b5_1_contains_e
  · exact b5_2_contains_e
  · exact b5_3_contains_e
  · exact b5_4_contains_e
  · exact b5_5_contains_e
lemma bRow6_contains (j : Fin 6) : (bRow6 j).Contains (basisBeta 6 j.val) := by
  fin_cases j
  · exact b6_0_contains_e
  · exact b6_1_contains_e
  · exact b6_2_contains_e
  · exact b6_3_contains_e
  · exact b6_4_contains_e
  · exact b6_5_contains_e
lemma bRow7_contains (j : Fin 6) : (bRow7 j).Contains (basisBeta 7 j.val) := by
  fin_cases j
  · exact b7_0_contains_e
  · exact b7_1_contains_e
  · exact b7_2_contains_e
  · exact b7_3_contains_e
  · exact b7_4_contains_e
  · exact b7_5_contains_e
lemma bRow8_contains (j : Fin 6) : (bRow8 j).Contains (basisBeta 8 j.val) := by
  fin_cases j
  · exact b8_0_contains_e
  · exact b8_1_contains_e
  · exact b8_2_contains_e
  · exact b8_3_contains_e
  · exact b8_4_contains_e
  · exact b8_5_contains_e
lemma bRow9_contains (j : Fin 6) : (bRow9 j).Contains (basisBeta 9 j.val) := by
  fin_cases j
  · exact b9_0_contains_e
  · exact b9_1_contains_e
  · exact b9_2_contains_e
  · exact b9_3_contains_e
  · exact b9_4_contains_e
  · exact b9_5_contains_e
lemma bRow10_contains (j : Fin 6) : (bRow10 j).Contains (basisBeta 10 j.val) := by
  fin_cases j
  · exact b10_0_contains_e
  · exact b10_1_contains_e
  · exact b10_2_contains_e
  · exact b10_3_contains_e
  · exact b10_4_contains_e
  · exact b10_5_contains_e
lemma bRow11_contains (j : Fin 6) : (bRow11 j).Contains (basisBeta 11 j.val) := by
  fin_cases j
  · exact b11_0_contains_e
  · exact b11_1_contains_e
  · exact b11_2_contains_e
  · exact b11_3_contains_e
  · exact b11_4_contains_e
  · exact b11_5_contains_e
lemma bTable_contains_e_oai (n : Fin 12) (j : Fin 6) : (bTable n j).Contains (basisBeta n.val j.val) := by
  fin_cases n
  · exact bRow0_contains j
  · exact bRow1_contains j
  · exact bRow2_contains j
  · exact bRow3_contains j
  · exact bRow4_contains j
  · exact bRow5_contains j
  · exact bRow6_contains j
  · exact bRow7_contains j
  · exact bRow8_contains j
  · exact bRow9_contains j
  · exact bRow10_contains j
  · exact bRow11_contains j
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.bTable_contains_e_oai := @OAI.SharpPlanar.IntegerAlpha.bTable_contains_e_oai
