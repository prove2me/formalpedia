-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s70
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T23:53:47.606484+00:00
-- url     : https://prove2.me/submissions/98256d1c-467d-488c-934c-22d6541457e9

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_57.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1761
import Theorems.hex_e5.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1762
import Theorems.hex_54.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1763
import Theorems.hex_b7.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1764
import Theorems.hex_c4.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1765
import Theorems.hex_b8.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1766
import Theorems.hex_4e.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1767
import Theorems.hex_9b.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1768
import Theorems.hex_3b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1769
import Theorems.hex_d3.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1770
import Theorems.hex_20.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1771
import Theorems.hex_5d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1772
import Theorems.hex_1e.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1773
import Theorems.hex_97.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1774
import Theorems.hex_80.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1775
import Theorems.hex_95.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1776
import Theorems.hex_d0.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1777
import Theorems.hex_e6.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1778
import Theorems.hex_7f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1779
import Theorems.hex_98.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1780
import Theorems.hex_94.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1781
import Theorems.hex_95.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1782
import Theorems.hex_37.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1783
import Theorems.hex_3c.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1784
import Theorems.hex_00.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1785

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52914500 <= b) (hhi : b < 52915000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52914520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1761 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52914540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1762 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52914560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1763 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52914580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1764 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52914600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1765 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52914620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1766 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52914640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1767 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52914660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1768 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52914680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1769 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52914700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1770 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52914720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1771 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52914740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1772 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52914760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1773 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52914780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1774 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52914800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1775 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52914820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1776 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52914840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1777 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52914860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1778 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52914880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1779 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52914900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1780 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52914920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1781 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52914940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1782 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52914960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1783 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52914980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1784 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1785 b hb (by omega) (by omega)
