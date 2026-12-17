-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_warzone_52
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T00:21:04.657142+00:00
-- url     : https://prove2.me/submissions/79ff938f-9b3f-4b45-974b-c216966ee761

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_70.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065300
import Theorems.hex_26.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065301
import Theorems.hex_95.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065302
import Theorems.hex_4d.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065303
import Theorems.hex_bd.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065304
import Theorems.hex_b3.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065305
import Theorems.hex_d9.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065306
import Theorems.hex_8e.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065307
import Theorems.hex_64.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065308
import Theorems.hex_9b.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065309
import Theorems.hex_9e.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065310
import Theorems.hex_49.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065311
import Theorems.hex_fb.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065312
import Theorems.hex_9d.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065313
import Theorems.hex_5d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065314
import Theorems.hex_7b.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065315
import Theorems.hex_ec.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065316
import Theorems.hex_6f.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065317
import Theorems.hex_9e.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065318
import Theorems.hex_76.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065319
import Theorems.hex_23.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065320
import Theorems.hex_43.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065321
import Theorems.hex_df.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065322
import Theorems.hex_1c.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065323
import Theorems.hex_86.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52_b52065324

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065300 <= b) (hhi : b < 52065325) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065301
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065300 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065302
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065301 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065303
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065302 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065304
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065303 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065305
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065304 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065306
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065305 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065307
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065306 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065308
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065307 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065309
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065308 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065310
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065309 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065311
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065310 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065312
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065311 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065313
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065312 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065314
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065313 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065315
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065314 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065316
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065315 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065317
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065316 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065318
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065317 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065319
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065318 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065320
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065319 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065321
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065320 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065322
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065321 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065323
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065322 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065324
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065323 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065324 b hb (by omega) (by omega)
