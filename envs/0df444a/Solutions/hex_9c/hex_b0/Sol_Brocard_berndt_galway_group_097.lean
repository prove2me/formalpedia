-- Prove2me | solution 1 for Brocard.berndt_galway_group_097
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-14T12:55:23.053702+00:00
-- url     : https://prove2.me/submissions/e01035ef-d6f4-4447-97f8-9e4e4af7d385

import Mathlib.Data.Nat.Factorial.Basic
import Theorems.hex_33.hex_0c.Thm_Brocard_berndt_galway_chunk_4449
import Theorems.hex_82.hex_f6.Thm_Brocard_berndt_galway_chunk_4450
import Theorems.hex_19.hex_c2.Thm_Brocard_berndt_galway_chunk_4451
import Theorems.hex_19.hex_a7.Thm_Brocard_berndt_galway_chunk_4452
import Theorems.hex_bc.hex_7b.Thm_Brocard_berndt_galway_chunk_4453
import Theorems.hex_e4.hex_47.Thm_Brocard_berndt_galway_chunk_4454
import Theorems.hex_73.hex_69.Thm_Brocard_berndt_galway_chunk_4455
import Theorems.hex_bc.hex_9f.Thm_Brocard_berndt_galway_chunk_4456
import Theorems.hex_12.hex_0a.Thm_Brocard_berndt_galway_chunk_4457
import Theorems.hex_50.hex_b7.Thm_Brocard_berndt_galway_chunk_4458
import Theorems.hex_4c.hex_07.Thm_Brocard_berndt_galway_chunk_4459
import Theorems.hex_18.hex_92.Thm_Brocard_berndt_galway_chunk_4460
import Theorems.hex_a3.hex_a4.Thm_Brocard_berndt_galway_chunk_4461
import Theorems.hex_7a.hex_39.Thm_Brocard_berndt_galway_chunk_4462
import Theorems.hex_48.hex_6d.Thm_Brocard_berndt_galway_chunk_4463
import Theorems.hex_d3.hex_90.Thm_Brocard_berndt_galway_chunk_4464
import Theorems.hex_be.hex_11.Thm_Brocard_berndt_galway_chunk_4465
import Theorems.hex_8f.hex_79.Thm_Brocard_berndt_galway_chunk_4466
import Theorems.hex_6b.hex_10.Thm_Brocard_berndt_galway_chunk_4467
import Theorems.hex_c9.hex_6b.Thm_Brocard_berndt_galway_chunk_4468
import Theorems.hex_26.hex_8d.Thm_Brocard_berndt_galway_chunk_4469
import Theorems.hex_b3.hex_28.Thm_Brocard_berndt_galway_chunk_4470
import Theorems.hex_ae.hex_0a.Thm_Brocard_berndt_galway_chunk_4471
import Theorems.hex_78.hex_44.Thm_Brocard_berndt_galway_chunk_4472
import Theorems.hex_fa.hex_78.Thm_Brocard_berndt_galway_chunk_4473
import Theorems.hex_79.hex_b1.Thm_Brocard_berndt_galway_chunk_4474
import Theorems.hex_74.hex_9c.Thm_Brocard_berndt_galway_chunk_4475
import Theorems.hex_f1.hex_90.Thm_Brocard_berndt_galway_chunk_4476
import Theorems.hex_29.hex_49.Thm_Brocard_berndt_galway_chunk_4477
import Theorems.hex_4f.hex_f2.Thm_Brocard_berndt_galway_chunk_4478
import Theorems.hex_c0.hex_76.Thm_Brocard_berndt_galway_chunk_4479
import Theorems.hex_96.hex_35.Thm_Brocard_berndt_galway_chunk_4480
import Theorems.hex_d8.hex_35.Thm_Brocard_berndt_galway_chunk_4481
import Theorems.hex_03.hex_4c.Thm_Brocard_berndt_galway_chunk_4482
import Theorems.hex_67.hex_58.Thm_Brocard_berndt_galway_chunk_4483
import Theorems.hex_a5.hex_27.Thm_Brocard_berndt_galway_chunk_4484
import Theorems.hex_50.hex_90.Thm_Brocard_berndt_galway_chunk_4485
import Theorems.hex_26.hex_4e.Thm_Brocard_berndt_galway_chunk_4486
import Theorems.hex_d3.hex_5e.Thm_Brocard_berndt_galway_chunk_4487
import Theorems.hex_3a.hex_62.Thm_Brocard_berndt_galway_chunk_4488
import Theorems.hex_5c.hex_69.Thm_Brocard_berndt_galway_chunk_4489
import Theorems.hex_3a.hex_47.Thm_Brocard_berndt_galway_chunk_4490
import Theorems.hex_f8.hex_f3.Thm_Brocard_berndt_galway_chunk_4491
import Theorems.hex_20.hex_ff.Thm_Brocard_berndt_galway_chunk_4492
import Theorems.hex_82.hex_75.Thm_Brocard_berndt_galway_chunk_4493
import Theorems.hex_75.hex_9a.Thm_Brocard_berndt_galway_chunk_4494
import Theorems.hex_a7.hex_47.Thm_Brocard_berndt_galway_chunk_4495

theorem solution (n m : ℕ) (h1 : 800000000 ≤ n) (h2 : n < 808453237) (h : Nat.factorial n + 1 = m ^ 2) : False := by
  rcases Nat.lt_or_ge n 804316546 with hs0 | hs0
  · -- n < 804316546
    rcases Nat.lt_or_ge n 802158273 with hs1 | hs1
    · -- n < 802158273
      rcases Nat.lt_or_ge n 801079136 with hs2 | hs2
      · -- n < 801079136
        rcases Nat.lt_or_ge n 800539568 with hs3 | hs3
        · -- n < 800539568
          rcases Nat.lt_or_ge n 800359712 with hs4 | hs4
          · -- n < 800359712
            rcases Nat.lt_or_ge n 800179856 with hs5 | hs5
            · -- n < 800179856
              exact Brocard.berndt_galway_chunk_4449 n m (by omega) (by omega) h
            · -- n >= 800179856
              exact Brocard.berndt_galway_chunk_4450 n m (by omega) (by omega) h
          · -- n >= 800359712
            exact Brocard.berndt_galway_chunk_4451 n m (by omega) (by omega) h
        · -- n >= 800539568
          rcases Nat.lt_or_ge n 800899280 with hs4 | hs4
          · -- n < 800899280
            rcases Nat.lt_or_ge n 800719424 with hs5 | hs5
            · -- n < 800719424
              exact Brocard.berndt_galway_chunk_4452 n m (by omega) (by omega) h
            · -- n >= 800719424
              exact Brocard.berndt_galway_chunk_4453 n m (by omega) (by omega) h
          · -- n >= 800899280
            exact Brocard.berndt_galway_chunk_4454 n m (by omega) (by omega) h
      · -- n >= 801079136
        rcases Nat.lt_or_ge n 801618705 with hs3 | hs3
        · -- n < 801618705
          rcases Nat.lt_or_ge n 801438848 with hs4 | hs4
          · -- n < 801438848
            rcases Nat.lt_or_ge n 801258992 with hs5 | hs5
            · -- n < 801258992
              exact Brocard.berndt_galway_chunk_4455 n m (by omega) (by omega) h
            · -- n >= 801258992
              exact Brocard.berndt_galway_chunk_4456 n m (by omega) (by omega) h
          · -- n >= 801438848
            exact Brocard.berndt_galway_chunk_4457 n m (by omega) (by omega) h
        · -- n >= 801618705
          rcases Nat.lt_or_ge n 801978417 with hs4 | hs4
          · -- n < 801978417
            rcases Nat.lt_or_ge n 801798561 with hs5 | hs5
            · -- n < 801798561
              exact Brocard.berndt_galway_chunk_4458 n m (by omega) (by omega) h
            · -- n >= 801798561
              exact Brocard.berndt_galway_chunk_4459 n m (by omega) (by omega) h
          · -- n >= 801978417
            exact Brocard.berndt_galway_chunk_4460 n m (by omega) (by omega) h
    · -- n >= 802158273
      rcases Nat.lt_or_ge n 803237410 with hs2 | hs2
      · -- n < 803237410
        rcases Nat.lt_or_ge n 802697841 with hs3 | hs3
        · -- n < 802697841
          rcases Nat.lt_or_ge n 802517985 with hs4 | hs4
          · -- n < 802517985
            rcases Nat.lt_or_ge n 802338129 with hs5 | hs5
            · -- n < 802338129
              exact Brocard.berndt_galway_chunk_4461 n m (by omega) (by omega) h
            · -- n >= 802338129
              exact Brocard.berndt_galway_chunk_4462 n m (by omega) (by omega) h
          · -- n >= 802517985
            exact Brocard.berndt_galway_chunk_4463 n m (by omega) (by omega) h
        · -- n >= 802697841
          rcases Nat.lt_or_ge n 803057553 with hs4 | hs4
          · -- n < 803057553
            rcases Nat.lt_or_ge n 802877697 with hs5 | hs5
            · -- n < 802877697
              exact Brocard.berndt_galway_chunk_4464 n m (by omega) (by omega) h
            · -- n >= 802877697
              exact Brocard.berndt_galway_chunk_4465 n m (by omega) (by omega) h
          · -- n >= 803057553
            exact Brocard.berndt_galway_chunk_4466 n m (by omega) (by omega) h
      · -- n >= 803237410
        rcases Nat.lt_or_ge n 803776978 with hs3 | hs3
        · -- n < 803776978
          rcases Nat.lt_or_ge n 803597122 with hs4 | hs4
          · -- n < 803597122
            rcases Nat.lt_or_ge n 803417266 with hs5 | hs5
            · -- n < 803417266
              exact Brocard.berndt_galway_chunk_4467 n m (by omega) (by omega) h
            · -- n >= 803417266
              exact Brocard.berndt_galway_chunk_4468 n m (by omega) (by omega) h
          · -- n >= 803597122
            exact Brocard.berndt_galway_chunk_4469 n m (by omega) (by omega) h
        · -- n >= 803776978
          rcases Nat.lt_or_ge n 804136690 with hs4 | hs4
          · -- n < 804136690
            rcases Nat.lt_or_ge n 803956834 with hs5 | hs5
            · -- n < 803956834
              exact Brocard.berndt_galway_chunk_4470 n m (by omega) (by omega) h
            · -- n >= 803956834
              exact Brocard.berndt_galway_chunk_4471 n m (by omega) (by omega) h
          · -- n >= 804136690
            exact Brocard.berndt_galway_chunk_4472 n m (by omega) (by omega) h
  · -- n >= 804316546
    rcases Nat.lt_or_ge n 806474820 with hs1 | hs1
    · -- n < 806474820
      rcases Nat.lt_or_ge n 805395683 with hs2 | hs2
      · -- n < 805395683
        rcases Nat.lt_or_ge n 804856115 with hs3 | hs3
        · -- n < 804856115
          rcases Nat.lt_or_ge n 804676258 with hs4 | hs4
          · -- n < 804676258
            rcases Nat.lt_or_ge n 804496402 with hs5 | hs5
            · -- n < 804496402
              exact Brocard.berndt_galway_chunk_4473 n m (by omega) (by omega) h
            · -- n >= 804496402
              exact Brocard.berndt_galway_chunk_4474 n m (by omega) (by omega) h
          · -- n >= 804676258
            exact Brocard.berndt_galway_chunk_4475 n m (by omega) (by omega) h
        · -- n >= 804856115
          rcases Nat.lt_or_ge n 805215827 with hs4 | hs4
          · -- n < 805215827
            rcases Nat.lt_or_ge n 805035971 with hs5 | hs5
            · -- n < 805035971
              exact Brocard.berndt_galway_chunk_4476 n m (by omega) (by omega) h
            · -- n >= 805035971
              exact Brocard.berndt_galway_chunk_4477 n m (by omega) (by omega) h
          · -- n >= 805215827
            exact Brocard.berndt_galway_chunk_4478 n m (by omega) (by omega) h
      · -- n >= 805395683
        rcases Nat.lt_or_ge n 805935251 with hs3 | hs3
        · -- n < 805935251
          rcases Nat.lt_or_ge n 805755395 with hs4 | hs4
          · -- n < 805755395
            rcases Nat.lt_or_ge n 805575539 with hs5 | hs5
            · -- n < 805575539
              exact Brocard.berndt_galway_chunk_4479 n m (by omega) (by omega) h
            · -- n >= 805575539
              exact Brocard.berndt_galway_chunk_4480 n m (by omega) (by omega) h
          · -- n >= 805755395
            exact Brocard.berndt_galway_chunk_4481 n m (by omega) (by omega) h
        · -- n >= 805935251
          rcases Nat.lt_or_ge n 806294964 with hs4 | hs4
          · -- n < 806294964
            rcases Nat.lt_or_ge n 806115107 with hs5 | hs5
            · -- n < 806115107
              exact Brocard.berndt_galway_chunk_4482 n m (by omega) (by omega) h
            · -- n >= 806115107
              exact Brocard.berndt_galway_chunk_4483 n m (by omega) (by omega) h
          · -- n >= 806294964
            exact Brocard.berndt_galway_chunk_4484 n m (by omega) (by omega) h
    · -- n >= 806474820
      rcases Nat.lt_or_ge n 807553956 with hs2 | hs2
      · -- n < 807553956
        rcases Nat.lt_or_ge n 807014388 with hs3 | hs3
        · -- n < 807014388
          rcases Nat.lt_or_ge n 806834532 with hs4 | hs4
          · -- n < 806834532
            rcases Nat.lt_or_ge n 806654676 with hs5 | hs5
            · -- n < 806654676
              exact Brocard.berndt_galway_chunk_4485 n m (by omega) (by omega) h
            · -- n >= 806654676
              exact Brocard.berndt_galway_chunk_4486 n m (by omega) (by omega) h
          · -- n >= 806834532
            exact Brocard.berndt_galway_chunk_4487 n m (by omega) (by omega) h
        · -- n >= 807014388
          rcases Nat.lt_or_ge n 807374100 with hs4 | hs4
          · -- n < 807374100
            rcases Nat.lt_or_ge n 807194244 with hs5 | hs5
            · -- n < 807194244
              exact Brocard.berndt_galway_chunk_4488 n m (by omega) (by omega) h
            · -- n >= 807194244
              exact Brocard.berndt_galway_chunk_4489 n m (by omega) (by omega) h
          · -- n >= 807374100
            exact Brocard.berndt_galway_chunk_4490 n m (by omega) (by omega) h
      · -- n >= 807553956
        rcases Nat.lt_or_ge n 808093525 with hs3 | hs3
        · -- n < 808093525
          rcases Nat.lt_or_ge n 807913669 with hs4 | hs4
          · -- n < 807913669
            rcases Nat.lt_or_ge n 807733812 with hs5 | hs5
            · -- n < 807733812
              exact Brocard.berndt_galway_chunk_4491 n m (by omega) (by omega) h
            · -- n >= 807733812
              exact Brocard.berndt_galway_chunk_4492 n m (by omega) (by omega) h
          · -- n >= 807913669
            exact Brocard.berndt_galway_chunk_4493 n m (by omega) (by omega) h
        · -- n >= 808093525
          rcases Nat.lt_or_ge n 808273381 with hs4 | hs4
          · -- n < 808273381
            exact Brocard.berndt_galway_chunk_4494 n m (by omega) (by omega) h
          · -- n >= 808273381
            exact Brocard.berndt_galway_chunk_4495 n m (by omega) (by omega) h
