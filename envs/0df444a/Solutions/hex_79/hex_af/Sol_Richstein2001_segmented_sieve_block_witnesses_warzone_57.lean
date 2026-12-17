-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:23:07.815843+00:00
-- url     : https://prove2.me/submissions/830b7133-5665-467e-b7ad-53287e5535fe

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_02.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065425
import Theorems.hex_b3.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065426
import Theorems.hex_07.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065427
import Theorems.hex_26.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065428
import Theorems.hex_4c.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065429
import Theorems.hex_33.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065430
import Theorems.hex_54.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065431
import Theorems.hex_10.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065432
import Theorems.hex_74.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065433
import Theorems.hex_88.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065434
import Theorems.hex_6e.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065435
import Theorems.hex_74.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065436
import Theorems.hex_68.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065437
import Theorems.hex_81.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065438
import Theorems.hex_88.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065439
import Theorems.hex_7c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065440
import Theorems.hex_db.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065441
import Theorems.hex_3d.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065442
import Theorems.hex_9d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065443
import Theorems.hex_8f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065444
import Theorems.hex_9e.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065445
import Theorems.hex_94.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065446
import Theorems.hex_84.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065447
import Theorems.hex_72.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065448
import Theorems.hex_65.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57_b52065449

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065425 <= b) (hhi : b < 52065450) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065426
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065425 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065427
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065426 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065428
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065427 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065429
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065428 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065430
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065429 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065431
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065430 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065432
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065431 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065433
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065432 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065434
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065433 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065435
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065434 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065436
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065435 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065437
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065436 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065438
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065437 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065439
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065438 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065440
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065439 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065441
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065440 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065442
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065441 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065443
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065442 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065444
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065443 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065445
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065444 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065446
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065445 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065447
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065446 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065448
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065447 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065449
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065448 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065449 b hb (by omega) (by omega)
