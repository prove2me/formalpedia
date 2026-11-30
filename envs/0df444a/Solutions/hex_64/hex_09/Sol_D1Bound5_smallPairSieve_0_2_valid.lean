-- Prove2me | solution 1 for D1Bound5.smallPairSieve_0_2_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:40:48.189065+00:00
-- url     : https://prove2.me/submissions/a3111327-0798-4162-8d4b-32d1517d4fb0

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_b2.hex_b9.Thm_D1Bound5_smallPairMask_0_2_0_valid
import Theorems.hex_3f.hex_3e.Thm_D1Bound5_smallPairMask_0_2_10_valid
import Theorems.hex_43.hex_d1.Thm_D1Bound5_smallPairMask_0_2_11_valid
import Theorems.hex_59.hex_56.Thm_D1Bound5_smallPairMask_0_2_12_valid
import Theorems.hex_03.hex_09.Thm_D1Bound5_smallPairMask_0_2_13_valid
import Theorems.hex_5a.hex_9c.Thm_D1Bound5_smallPairMask_0_2_14_valid
import Theorems.hex_01.hex_4f.Thm_D1Bound5_smallPairMask_0_2_15_valid
import Theorems.hex_a7.hex_38.Thm_D1Bound5_smallPairMask_0_2_16_valid
import Theorems.hex_55.hex_2e.Thm_D1Bound5_smallPairMask_0_2_17_valid
import Theorems.hex_78.hex_55.Thm_D1Bound5_smallPairMask_0_2_18_valid
import Theorems.hex_60.hex_9e.Thm_D1Bound5_smallPairMask_0_2_19_valid
import Theorems.hex_bc.hex_25.Thm_D1Bound5_smallPairMask_0_2_1_valid
import Theorems.hex_e3.hex_8e.Thm_D1Bound5_smallPairMask_0_2_20_valid
import Theorems.hex_05.hex_cd.Thm_D1Bound5_smallPairMask_0_2_21_valid
import Theorems.hex_9c.hex_bb.Thm_D1Bound5_smallPairMask_0_2_22_valid
import Theorems.hex_90.hex_59.Thm_D1Bound5_smallPairMask_0_2_23_valid
import Theorems.hex_12.hex_99.Thm_D1Bound5_smallPairMask_0_2_24_valid
import Theorems.hex_2b.hex_78.Thm_D1Bound5_smallPairMask_0_2_2_valid
import Theorems.hex_d1.hex_75.Thm_D1Bound5_smallPairMask_0_2_3_valid
import Theorems.hex_ae.hex_6b.Thm_D1Bound5_smallPairMask_0_2_4_valid
import Theorems.hex_e5.hex_86.Thm_D1Bound5_smallPairMask_0_2_5_valid
import Theorems.hex_da.hex_7d.Thm_D1Bound5_smallPairMask_0_2_6_valid
import Theorems.hex_3b.hex_48.Thm_D1Bound5_smallPairMask_0_2_7_valid
import Theorems.hex_a0.hex_91.Thm_D1Bound5_smallPairMask_0_2_8_valid
import Theorems.hex_a0.hex_e7.Thm_D1Bound5_smallPairMask_0_2_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 0 2 smallPairSieve_0_2 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_0_2_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_0_2_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_0_2_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_0_2_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_0_2_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_0_2_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_0_2_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_0_2_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_0_2_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_0_2_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_0_2_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_0_2_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_0_2_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_0_2_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_0_2_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_0_2_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_0_2_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_0_2_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_0_2_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_0_2_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_0_2_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_0_2_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_0_2_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_0_2_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_0_2_24_valid (
                                                      coordinateSquareSieveValid_nil 0 2)))))))))))))))))))))))))

end D1Bound5
end
