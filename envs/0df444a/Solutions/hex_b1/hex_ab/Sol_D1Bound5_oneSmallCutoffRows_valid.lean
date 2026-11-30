-- Prove2me | solution 1 for D1Bound5.oneSmallCutoffRows_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-23T23:48:06.369742+00:00
-- url     : https://prove2.me/submissions/9b7d69d5-3a55-4d6f-809e-d760a1a13e3c

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Theorems.hex_61.hex_36.Thm_D1Bound5_oneSmallCutoffRow_0_valid
import Theorems.hex_62.hex_c0.Thm_D1Bound5_oneSmallCutoffRow_10_valid
import Theorems.hex_77.hex_e1.Thm_D1Bound5_oneSmallCutoffRow_11_valid
import Theorems.hex_68.hex_95.Thm_D1Bound5_oneSmallCutoffRow_12_valid
import Theorems.hex_e5.hex_a1.Thm_D1Bound5_oneSmallCutoffRow_13_valid
import Theorems.hex_23.hex_95.Thm_D1Bound5_oneSmallCutoffRow_14_valid
import Theorems.hex_33.hex_69.Thm_D1Bound5_oneSmallCutoffRow_15_valid
import Theorems.hex_4a.hex_40.Thm_D1Bound5_oneSmallCutoffRow_16_valid
import Theorems.hex_30.hex_0e.Thm_D1Bound5_oneSmallCutoffRow_17_valid
import Theorems.hex_9c.hex_bd.Thm_D1Bound5_oneSmallCutoffRow_18_valid
import Theorems.hex_b4.hex_ed.Thm_D1Bound5_oneSmallCutoffRow_19_valid
import Theorems.hex_04.hex_6f.Thm_D1Bound5_oneSmallCutoffRow_1_valid
import Theorems.hex_de.hex_2c.Thm_D1Bound5_oneSmallCutoffRow_20_valid
import Theorems.hex_c2.hex_94.Thm_D1Bound5_oneSmallCutoffRow_21_valid
import Theorems.hex_c3.hex_33.Thm_D1Bound5_oneSmallCutoffRow_22_valid
import Theorems.hex_c4.hex_6c.Thm_D1Bound5_oneSmallCutoffRow_23_valid
import Theorems.hex_32.hex_12.Thm_D1Bound5_oneSmallCutoffRow_24_valid
import Theorems.hex_64.hex_9c.Thm_D1Bound5_oneSmallCutoffRow_25_valid
import Theorems.hex_84.hex_6b.Thm_D1Bound5_oneSmallCutoffRow_26_valid
import Theorems.hex_04.hex_9a.Thm_D1Bound5_oneSmallCutoffRow_27_valid
import Theorems.hex_35.hex_8a.Thm_D1Bound5_oneSmallCutoffRow_28_valid
import Theorems.hex_19.hex_2d.Thm_D1Bound5_oneSmallCutoffRow_29_valid
import Theorems.hex_f3.hex_a6.Thm_D1Bound5_oneSmallCutoffRow_2_valid
import Theorems.hex_a0.hex_4e.Thm_D1Bound5_oneSmallCutoffRow_30_valid
import Theorems.hex_53.hex_ea.Thm_D1Bound5_oneSmallCutoffRow_31_valid
import Theorems.hex_9b.hex_24.Thm_D1Bound5_oneSmallCutoffRow_32_valid
import Theorems.hex_28.hex_6e.Thm_D1Bound5_oneSmallCutoffRow_33_valid
import Theorems.hex_10.hex_e0.Thm_D1Bound5_oneSmallCutoffRow_34_valid
import Theorems.hex_51.hex_39.Thm_D1Bound5_oneSmallCutoffRow_35_valid
import Theorems.hex_55.hex_e0.Thm_D1Bound5_oneSmallCutoffRow_36_valid
import Theorems.hex_2a.hex_02.Thm_D1Bound5_oneSmallCutoffRow_37_valid
import Theorems.hex_6a.hex_fc.Thm_D1Bound5_oneSmallCutoffRow_38_valid
import Theorems.hex_4e.hex_7b.Thm_D1Bound5_oneSmallCutoffRow_39_valid
import Theorems.hex_dc.hex_5e.Thm_D1Bound5_oneSmallCutoffRow_3_valid
import Theorems.hex_34.hex_c3.Thm_D1Bound5_oneSmallCutoffRow_40_valid
import Theorems.hex_38.hex_ef.Thm_D1Bound5_oneSmallCutoffRow_41_valid
import Theorems.hex_81.hex_57.Thm_D1Bound5_oneSmallCutoffRow_42_valid
import Theorems.hex_65.hex_f6.Thm_D1Bound5_oneSmallCutoffRow_43_valid
import Theorems.hex_d7.hex_be.Thm_D1Bound5_oneSmallCutoffRow_44_valid
import Theorems.hex_3b.hex_a9.Thm_D1Bound5_oneSmallCutoffRow_45_valid
import Theorems.hex_94.hex_88.Thm_D1Bound5_oneSmallCutoffRow_46_valid
import Theorems.hex_4c.hex_ea.Thm_D1Bound5_oneSmallCutoffRow_47_valid
import Theorems.hex_a1.hex_72.Thm_D1Bound5_oneSmallCutoffRow_48_valid
import Theorems.hex_ed.hex_7e.Thm_D1Bound5_oneSmallCutoffRow_49_valid
import Theorems.hex_6f.hex_a9.Thm_D1Bound5_oneSmallCutoffRow_4_valid
import Theorems.hex_05.hex_b7.Thm_D1Bound5_oneSmallCutoffRow_50_valid
import Theorems.hex_28.hex_eb.Thm_D1Bound5_oneSmallCutoffRow_51_valid
import Theorems.hex_be.hex_bb.Thm_D1Bound5_oneSmallCutoffRow_52_valid
import Theorems.hex_7f.hex_9b.Thm_D1Bound5_oneSmallCutoffRow_53_valid
import Theorems.hex_26.hex_fc.Thm_D1Bound5_oneSmallCutoffRow_54_valid
import Theorems.hex_60.hex_6a.Thm_D1Bound5_oneSmallCutoffRow_55_valid
import Theorems.hex_f4.hex_f7.Thm_D1Bound5_oneSmallCutoffRow_56_valid
import Theorems.hex_e4.hex_c9.Thm_D1Bound5_oneSmallCutoffRow_5_valid
import Theorems.hex_a1.hex_9e.Thm_D1Bound5_oneSmallCutoffRow_6_valid
import Theorems.hex_25.hex_4f.Thm_D1Bound5_oneSmallCutoffRow_7_valid
import Theorems.hex_09.hex_bf.Thm_D1Bound5_oneSmallCutoffRow_8_valid
import Theorems.hex_a5.hex_5d.Thm_D1Bound5_oneSmallCutoffRow_9_valid

section
namespace D1Bound5
open QuadInt



namespace OneSmallCutoffRow



























end OneSmallCutoffRow

set_option maxRecDepth 100000
set_option maxHeartbeats 0







































































































































































































































/-- Every arithmetic row is kernel checked separately. -/
theorem _root_.solution (r : OneSmallCutoffRow)
    (hr : r ∈ oneSmallCutoffRows) : r.Valid := by
  simp only [oneSmallCutoffRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oneSmallCutoffRow_0_valid
  · exact oneSmallCutoffRow_1_valid
  · exact oneSmallCutoffRow_2_valid
  · exact oneSmallCutoffRow_3_valid
  · exact oneSmallCutoffRow_4_valid
  · exact oneSmallCutoffRow_5_valid
  · exact oneSmallCutoffRow_6_valid
  · exact oneSmallCutoffRow_7_valid
  · exact oneSmallCutoffRow_8_valid
  · exact oneSmallCutoffRow_9_valid
  · exact oneSmallCutoffRow_10_valid
  · exact oneSmallCutoffRow_11_valid
  · exact oneSmallCutoffRow_12_valid
  · exact oneSmallCutoffRow_13_valid
  · exact oneSmallCutoffRow_14_valid
  · exact oneSmallCutoffRow_15_valid
  · exact oneSmallCutoffRow_16_valid
  · exact oneSmallCutoffRow_17_valid
  · exact oneSmallCutoffRow_18_valid
  · exact oneSmallCutoffRow_19_valid
  · exact oneSmallCutoffRow_20_valid
  · exact oneSmallCutoffRow_21_valid
  · exact oneSmallCutoffRow_22_valid
  · exact oneSmallCutoffRow_23_valid
  · exact oneSmallCutoffRow_24_valid
  · exact oneSmallCutoffRow_25_valid
  · exact oneSmallCutoffRow_26_valid
  · exact oneSmallCutoffRow_27_valid
  · exact oneSmallCutoffRow_28_valid
  · exact oneSmallCutoffRow_29_valid
  · exact oneSmallCutoffRow_30_valid
  · exact oneSmallCutoffRow_31_valid
  · exact oneSmallCutoffRow_32_valid
  · exact oneSmallCutoffRow_33_valid
  · exact oneSmallCutoffRow_34_valid
  · exact oneSmallCutoffRow_35_valid
  · exact oneSmallCutoffRow_36_valid
  · exact oneSmallCutoffRow_37_valid
  · exact oneSmallCutoffRow_38_valid
  · exact oneSmallCutoffRow_39_valid
  · exact oneSmallCutoffRow_40_valid
  · exact oneSmallCutoffRow_41_valid
  · exact oneSmallCutoffRow_42_valid
  · exact oneSmallCutoffRow_43_valid
  · exact oneSmallCutoffRow_44_valid
  · exact oneSmallCutoffRow_45_valid
  · exact oneSmallCutoffRow_46_valid
  · exact oneSmallCutoffRow_47_valid
  · exact oneSmallCutoffRow_48_valid
  · exact oneSmallCutoffRow_49_valid
  · exact oneSmallCutoffRow_50_valid
  · exact oneSmallCutoffRow_51_valid
  · exact oneSmallCutoffRow_52_valid
  · exact oneSmallCutoffRow_53_valid
  · exact oneSmallCutoffRow_54_valid
  · exact oneSmallCutoffRow_55_valid
  · exact oneSmallCutoffRow_56_valid





end D1Bound5
end
