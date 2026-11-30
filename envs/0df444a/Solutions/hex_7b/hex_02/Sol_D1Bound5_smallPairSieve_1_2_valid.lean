-- Prove2me | solution 1 for D1Bound5.smallPairSieve_1_2_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:39:04.930461+00:00
-- url     : https://prove2.me/submissions/62ef5834-1c2c-4139-8e96-8109988bb2c0

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_c1.hex_b1.Thm_D1Bound5_smallPairMask_1_2_0_valid
import Theorems.hex_1b.hex_96.Thm_D1Bound5_smallPairMask_1_2_10_valid
import Theorems.hex_80.hex_e7.Thm_D1Bound5_smallPairMask_1_2_11_valid
import Theorems.hex_da.hex_ac.Thm_D1Bound5_smallPairMask_1_2_12_valid
import Theorems.hex_6c.hex_ed.Thm_D1Bound5_smallPairMask_1_2_13_valid
import Theorems.hex_ba.hex_99.Thm_D1Bound5_smallPairMask_1_2_14_valid
import Theorems.hex_a9.hex_30.Thm_D1Bound5_smallPairMask_1_2_15_valid
import Theorems.hex_ef.hex_ff.Thm_D1Bound5_smallPairMask_1_2_16_valid
import Theorems.hex_09.hex_5e.Thm_D1Bound5_smallPairMask_1_2_17_valid
import Theorems.hex_b7.hex_0c.Thm_D1Bound5_smallPairMask_1_2_18_valid
import Theorems.hex_9c.hex_2a.Thm_D1Bound5_smallPairMask_1_2_19_valid
import Theorems.hex_f9.hex_f3.Thm_D1Bound5_smallPairMask_1_2_1_valid
import Theorems.hex_00.hex_63.Thm_D1Bound5_smallPairMask_1_2_20_valid
import Theorems.hex_ba.hex_38.Thm_D1Bound5_smallPairMask_1_2_21_valid
import Theorems.hex_aa.hex_9e.Thm_D1Bound5_smallPairMask_1_2_22_valid
import Theorems.hex_40.hex_56.Thm_D1Bound5_smallPairMask_1_2_23_valid
import Theorems.hex_47.hex_19.Thm_D1Bound5_smallPairMask_1_2_24_valid
import Theorems.hex_14.hex_53.Thm_D1Bound5_smallPairMask_1_2_2_valid
import Theorems.hex_cc.hex_95.Thm_D1Bound5_smallPairMask_1_2_3_valid
import Theorems.hex_0b.hex_f4.Thm_D1Bound5_smallPairMask_1_2_4_valid
import Theorems.hex_00.hex_4e.Thm_D1Bound5_smallPairMask_1_2_5_valid
import Theorems.hex_06.hex_f4.Thm_D1Bound5_smallPairMask_1_2_6_valid
import Theorems.hex_8c.hex_bb.Thm_D1Bound5_smallPairMask_1_2_7_valid
import Theorems.hex_02.hex_9e.Thm_D1Bound5_smallPairMask_1_2_8_valid
import Theorems.hex_e8.hex_ce.Thm_D1Bound5_smallPairMask_1_2_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 1 2 smallPairSieve_1_2 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_1_2_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_1_2_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_1_2_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_1_2_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_1_2_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_1_2_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_1_2_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_1_2_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_1_2_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_1_2_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_1_2_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_1_2_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_1_2_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_1_2_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_1_2_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_1_2_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_1_2_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_1_2_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_1_2_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_1_2_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_1_2_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_1_2_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_1_2_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_1_2_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_1_2_24_valid (
                                                      coordinateSquareSieveValid_nil 1 2)))))))))))))))))))))))))

end D1Bound5
end
