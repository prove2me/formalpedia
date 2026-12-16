-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:37.57926+00:00
-- url     : https://prove2.me/submissions/d9c14d8a-0bd4-4312-9346-72cba103207b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a9.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999875
import Theorems.hex_fc.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999876
import Theorems.hex_27.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999877
import Theorems.hex_04.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999878
import Theorems.hex_75.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999879
import Theorems.hex_6c.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999880
import Theorems.hex_da.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999881
import Theorems.hex_7f.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999882
import Theorems.hex_14.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999883
import Theorems.hex_4e.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999884
import Theorems.hex_73.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999885
import Theorems.hex_8f.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999886
import Theorems.hex_4c.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999887
import Theorems.hex_a6.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999888
import Theorems.hex_c1.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999889
import Theorems.hex_aa.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999890
import Theorems.hex_5e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999891
import Theorems.hex_77.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999892
import Theorems.hex_32.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999893
import Theorems.hex_dd.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999894
import Theorems.hex_50.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999895
import Theorems.hex_94.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999896
import Theorems.hex_1c.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999897
import Theorems.hex_a1.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999898
import Theorems.hex_0a.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35_b52999899

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999875 <= b) (hhi : b < 52999900) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999876
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999875 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999877
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999876 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999878
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999877 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999879
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999878 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999880
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999879 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999881
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999880 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999882
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999881 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999883
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999882 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999884
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999883 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999885
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999884 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999886
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999885 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999887
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999886 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999888
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999887 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999889
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999888 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999890
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999889 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999891
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999890 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999892
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999891 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999893
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999892 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999894
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999893 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999895
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999894 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999896
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999895 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999897
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999896 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999898
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999897 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999899
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999898 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999899 b hb (by omega) (by omega)
