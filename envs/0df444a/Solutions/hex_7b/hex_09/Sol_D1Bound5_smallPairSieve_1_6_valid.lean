-- Prove2me | solution 1 for D1Bound5.smallPairSieve_1_6_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:40:50.941814+00:00
-- url     : https://prove2.me/submissions/a96daa3e-ac31-440a-aff3-bd6916f99201

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_d9.hex_ff.Thm_D1Bound5_smallPairMask_1_6_0_valid
import Theorems.hex_bf.hex_b2.Thm_D1Bound5_smallPairMask_1_6_10_valid
import Theorems.hex_7f.hex_9b.Thm_D1Bound5_smallPairMask_1_6_11_valid
import Theorems.hex_37.hex_07.Thm_D1Bound5_smallPairMask_1_6_12_valid
import Theorems.hex_cf.hex_3e.Thm_D1Bound5_smallPairMask_1_6_13_valid
import Theorems.hex_b5.hex_d7.Thm_D1Bound5_smallPairMask_1_6_14_valid
import Theorems.hex_94.hex_68.Thm_D1Bound5_smallPairMask_1_6_15_valid
import Theorems.hex_22.hex_b3.Thm_D1Bound5_smallPairMask_1_6_16_valid
import Theorems.hex_f7.hex_1d.Thm_D1Bound5_smallPairMask_1_6_17_valid
import Theorems.hex_04.hex_4c.Thm_D1Bound5_smallPairMask_1_6_18_valid
import Theorems.hex_9a.hex_01.Thm_D1Bound5_smallPairMask_1_6_19_valid
import Theorems.hex_de.hex_62.Thm_D1Bound5_smallPairMask_1_6_1_valid
import Theorems.hex_6e.hex_b6.Thm_D1Bound5_smallPairMask_1_6_20_valid
import Theorems.hex_32.hex_22.Thm_D1Bound5_smallPairMask_1_6_21_valid
import Theorems.hex_2b.hex_a3.Thm_D1Bound5_smallPairMask_1_6_22_valid
import Theorems.hex_e9.hex_39.Thm_D1Bound5_smallPairMask_1_6_23_valid
import Theorems.hex_f6.hex_2e.Thm_D1Bound5_smallPairMask_1_6_24_valid
import Theorems.hex_d8.hex_ad.Thm_D1Bound5_smallPairMask_1_6_2_valid
import Theorems.hex_0a.hex_56.Thm_D1Bound5_smallPairMask_1_6_3_valid
import Theorems.hex_22.hex_4e.Thm_D1Bound5_smallPairMask_1_6_4_valid
import Theorems.hex_56.hex_20.Thm_D1Bound5_smallPairMask_1_6_5_valid
import Theorems.hex_5f.hex_5e.Thm_D1Bound5_smallPairMask_1_6_6_valid
import Theorems.hex_98.hex_b9.Thm_D1Bound5_smallPairMask_1_6_7_valid
import Theorems.hex_54.hex_b8.Thm_D1Bound5_smallPairMask_1_6_8_valid
import Theorems.hex_14.hex_f9.Thm_D1Bound5_smallPairMask_1_6_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 1 6 smallPairSieve_1_6 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_1_6_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_1_6_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_1_6_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_1_6_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_1_6_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_1_6_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_1_6_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_1_6_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_1_6_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_1_6_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_1_6_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_1_6_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_1_6_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_1_6_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_1_6_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_1_6_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_1_6_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_1_6_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_1_6_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_1_6_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_1_6_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_1_6_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_1_6_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_1_6_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_1_6_24_valid (
                                                      coordinateSquareSieveValid_nil 1 6)))))))))))))))))))))))))

end D1Bound5
end
