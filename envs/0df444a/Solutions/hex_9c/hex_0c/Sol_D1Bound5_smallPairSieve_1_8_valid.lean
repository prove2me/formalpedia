-- Prove2me | solution 1 for D1Bound5.smallPairSieve_1_8_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:40:46.64633+00:00
-- url     : https://prove2.me/submissions/3d8a64cf-d775-46c1-9538-63765ed7ac30

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_67.hex_ce.Def_D1Bound5_SmallPairSieve_1_8_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_c9.hex_05.Thm_D1Bound5_smallPairMask_1_8_0_valid
import Theorems.hex_44.hex_05.Thm_D1Bound5_smallPairMask_1_8_10_valid
import Theorems.hex_d9.hex_38.Thm_D1Bound5_smallPairMask_1_8_11_valid
import Theorems.hex_c7.hex_2e.Thm_D1Bound5_smallPairMask_1_8_12_valid
import Theorems.hex_a6.hex_de.Thm_D1Bound5_smallPairMask_1_8_13_valid
import Theorems.hex_e7.hex_0d.Thm_D1Bound5_smallPairMask_1_8_14_valid
import Theorems.hex_dd.hex_c8.Thm_D1Bound5_smallPairMask_1_8_15_valid
import Theorems.hex_6d.hex_36.Thm_D1Bound5_smallPairMask_1_8_16_valid
import Theorems.hex_d9.hex_be.Thm_D1Bound5_smallPairMask_1_8_17_valid
import Theorems.hex_1e.hex_e4.Thm_D1Bound5_smallPairMask_1_8_18_valid
import Theorems.hex_bb.hex_02.Thm_D1Bound5_smallPairMask_1_8_19_valid
import Theorems.hex_0f.hex_9d.Thm_D1Bound5_smallPairMask_1_8_1_valid
import Theorems.hex_45.hex_a4.Thm_D1Bound5_smallPairMask_1_8_20_valid
import Theorems.hex_71.hex_f2.Thm_D1Bound5_smallPairMask_1_8_21_valid
import Theorems.hex_0f.hex_b9.Thm_D1Bound5_smallPairMask_1_8_22_valid
import Theorems.hex_44.hex_7e.Thm_D1Bound5_smallPairMask_1_8_23_valid
import Theorems.hex_b7.hex_91.Thm_D1Bound5_smallPairMask_1_8_24_valid
import Theorems.hex_6c.hex_03.Thm_D1Bound5_smallPairMask_1_8_2_valid
import Theorems.hex_94.hex_1c.Thm_D1Bound5_smallPairMask_1_8_3_valid
import Theorems.hex_19.hex_81.Thm_D1Bound5_smallPairMask_1_8_4_valid
import Theorems.hex_6b.hex_cf.Thm_D1Bound5_smallPairMask_1_8_5_valid
import Theorems.hex_ed.hex_a1.Thm_D1Bound5_smallPairMask_1_8_6_valid
import Theorems.hex_01.hex_c7.Thm_D1Bound5_smallPairMask_1_8_7_valid
import Theorems.hex_04.hex_1f.Thm_D1Bound5_smallPairMask_1_8_8_valid
import Theorems.hex_fb.hex_11.Thm_D1Bound5_smallPairMask_1_8_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 1 8 smallPairSieve_1_8 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_1_8_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_1_8_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_1_8_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_1_8_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_1_8_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_1_8_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_1_8_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_1_8_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_1_8_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_1_8_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_1_8_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_1_8_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_1_8_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_1_8_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_1_8_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_1_8_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_1_8_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_1_8_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_1_8_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_1_8_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_1_8_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_1_8_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_1_8_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_1_8_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_1_8_24_valid (
                                                      coordinateSquareSieveValid_nil 1 8)))))))))))))))))))))))))

end D1Bound5
end
