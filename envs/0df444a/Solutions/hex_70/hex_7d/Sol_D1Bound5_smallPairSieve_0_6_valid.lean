-- Prove2me | solution 1 for D1Bound5.smallPairSieve_0_6_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:39:04.148717+00:00
-- url     : https://prove2.me/submissions/0b86d280-82c8-45c5-8d96-50702a871727

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_b4.hex_42.Def_D1Bound5_SmallPairSieve_0_6_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_f2.hex_9e.Thm_D1Bound5_smallPairMask_0_6_0_valid
import Theorems.hex_7c.hex_3e.Thm_D1Bound5_smallPairMask_0_6_10_valid
import Theorems.hex_93.hex_f1.Thm_D1Bound5_smallPairMask_0_6_11_valid
import Theorems.hex_fc.hex_08.Thm_D1Bound5_smallPairMask_0_6_12_valid
import Theorems.hex_d4.hex_06.Thm_D1Bound5_smallPairMask_0_6_13_valid
import Theorems.hex_f9.hex_81.Thm_D1Bound5_smallPairMask_0_6_14_valid
import Theorems.hex_a1.hex_f3.Thm_D1Bound5_smallPairMask_0_6_15_valid
import Theorems.hex_4c.hex_ac.Thm_D1Bound5_smallPairMask_0_6_16_valid
import Theorems.hex_b9.hex_10.Thm_D1Bound5_smallPairMask_0_6_17_valid
import Theorems.hex_ad.hex_bf.Thm_D1Bound5_smallPairMask_0_6_18_valid
import Theorems.hex_03.hex_fa.Thm_D1Bound5_smallPairMask_0_6_19_valid
import Theorems.hex_24.hex_fb.Thm_D1Bound5_smallPairMask_0_6_1_valid
import Theorems.hex_aa.hex_de.Thm_D1Bound5_smallPairMask_0_6_20_valid
import Theorems.hex_bf.hex_6e.Thm_D1Bound5_smallPairMask_0_6_21_valid
import Theorems.hex_b2.hex_86.Thm_D1Bound5_smallPairMask_0_6_22_valid
import Theorems.hex_79.hex_05.Thm_D1Bound5_smallPairMask_0_6_23_valid
import Theorems.hex_64.hex_a8.Thm_D1Bound5_smallPairMask_0_6_24_valid
import Theorems.hex_e6.hex_d5.Thm_D1Bound5_smallPairMask_0_6_2_valid
import Theorems.hex_c6.hex_53.Thm_D1Bound5_smallPairMask_0_6_3_valid
import Theorems.hex_b8.hex_5b.Thm_D1Bound5_smallPairMask_0_6_4_valid
import Theorems.hex_a6.hex_26.Thm_D1Bound5_smallPairMask_0_6_5_valid
import Theorems.hex_da.hex_75.Thm_D1Bound5_smallPairMask_0_6_6_valid
import Theorems.hex_5b.hex_9e.Thm_D1Bound5_smallPairMask_0_6_7_valid
import Theorems.hex_0c.hex_ae.Thm_D1Bound5_smallPairMask_0_6_8_valid
import Theorems.hex_a1.hex_02.Thm_D1Bound5_smallPairMask_0_6_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 0 6 smallPairSieve_0_6 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_0_6_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_0_6_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_0_6_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_0_6_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_0_6_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_0_6_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_0_6_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_0_6_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_0_6_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_0_6_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_0_6_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_0_6_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_0_6_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_0_6_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_0_6_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_0_6_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_0_6_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_0_6_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_0_6_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_0_6_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_0_6_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_0_6_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_0_6_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_0_6_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_0_6_24_valid (
                                                      coordinateSquareSieveValid_nil 0 6)))))))))))))))))))))))))

end D1Bound5
end
