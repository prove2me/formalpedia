-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:41:24.248487+00:00
-- url     : https://prove2.me/submissions/f7640436-0746-457e-9594-6900842c40bd

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e4.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065150
import Theorems.hex_7d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065151
import Theorems.hex_70.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065152
import Theorems.hex_95.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065153
import Theorems.hex_19.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065154
import Theorems.hex_dd.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065155
import Theorems.hex_ec.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065156
import Theorems.hex_e4.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065157
import Theorems.hex_47.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065158
import Theorems.hex_e6.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065159
import Theorems.hex_b8.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065160
import Theorems.hex_40.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065161
import Theorems.hex_dc.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065162
import Theorems.hex_98.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065163
import Theorems.hex_e3.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065164
import Theorems.hex_61.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065165
import Theorems.hex_88.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065166
import Theorems.hex_c0.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065167
import Theorems.hex_e7.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065168
import Theorems.hex_cf.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065169
import Theorems.hex_31.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065170
import Theorems.hex_b0.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065171
import Theorems.hex_10.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065172
import Theorems.hex_e1.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065173
import Theorems.hex_e4.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46_b52065174

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065150 <= b) (hhi : b < 52065175) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065151
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065150 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065152
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065151 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065153
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065152 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065154
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065153 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065155
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065154 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065156
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065155 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065157
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065156 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065158
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065157 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065159
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065158 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065160
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065159 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065161
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065160 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065162
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065161 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065163
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065162 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065164
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065163 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065165
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065164 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065166
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065165 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065167
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065166 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065168
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065167 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065169
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065168 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065170
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065169 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065171
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065170 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065172
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065171 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065173
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065172 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065174
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065173 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065174 b hb (by omega) (by omega)
