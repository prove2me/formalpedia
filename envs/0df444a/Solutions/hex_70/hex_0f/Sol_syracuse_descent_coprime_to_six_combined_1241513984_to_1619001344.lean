-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_1241513984_to_1619001344
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:22.445717+00:00
-- url     : https://prove2.me/submissions/4653751a-f086-404e-b58b-ca4ebddff449

import Theorems.hex_75.hex_c3.Thm_syracuse_descent_coprime_to_six_1241513984_to_1254096896
import Theorems.hex_13.hex_86.Thm_syracuse_descent_coprime_to_six_1254096896_to_1266679808
import Theorems.hex_ed.hex_31.Thm_syracuse_descent_coprime_to_six_1266679808_to_1279262720
import Theorems.hex_b0.hex_2c.Thm_syracuse_descent_coprime_to_six_1279262720_to_1291845632
import Theorems.hex_22.hex_a0.Thm_syracuse_descent_coprime_to_six_1291845632_to_1304428544
import Theorems.hex_1d.hex_5f.Thm_syracuse_descent_coprime_to_six_1304428544_to_1317011456
import Theorems.hex_5f.hex_db.Thm_syracuse_descent_coprime_to_six_1317011456_to_1329594368
import Theorems.hex_fd.hex_cc.Thm_syracuse_descent_coprime_to_six_1329594368_to_1342177280
import Theorems.hex_5a.hex_9a.Thm_syracuse_descent_coprime_to_six_1342177280_to_1354760192
import Theorems.hex_5e.hex_35.Thm_syracuse_descent_coprime_to_six_1354760192_to_1367343104
import Theorems.hex_ca.hex_87.Thm_syracuse_descent_coprime_to_six_1367343104_to_1379926016
import Theorems.hex_6c.hex_67.Thm_syracuse_descent_coprime_to_six_1379926016_to_1392508928
import Theorems.hex_b6.hex_69.Thm_syracuse_descent_coprime_to_six_1392508928_to_1405091840
import Theorems.hex_70.hex_02.Thm_syracuse_descent_coprime_to_six_1405091840_to_1417674752
import Theorems.hex_f6.hex_c0.Thm_syracuse_descent_coprime_to_six_1417674752_to_1430257664
import Theorems.hex_7e.hex_20.Thm_syracuse_descent_coprime_to_six_1430257664_to_1442840576
import Theorems.hex_c4.hex_04.Thm_syracuse_descent_coprime_to_six_1442840576_to_1455423488
import Theorems.hex_d8.hex_2f.Thm_syracuse_descent_coprime_to_six_1455423488_to_1468006400
import Theorems.hex_2d.hex_31.Thm_syracuse_descent_coprime_to_six_1468006400_to_1480589312
import Theorems.hex_3a.hex_cc.Thm_syracuse_descent_coprime_to_six_1480589312_to_1493172224
import Theorems.hex_c0.hex_54.Thm_syracuse_descent_coprime_to_six_1493172224_to_1505755136
import Theorems.hex_3a.hex_40.Thm_syracuse_descent_coprime_to_six_1505755136_to_1518338048
import Theorems.hex_e4.hex_f3.Thm_syracuse_descent_coprime_to_six_1518338048_to_1530920960
import Theorems.hex_da.hex_71.Thm_syracuse_descent_coprime_to_six_1530920960_to_1543503872
import Theorems.hex_f9.hex_50.Thm_syracuse_descent_coprime_to_six_1543503872_to_1556086784
import Theorems.hex_a9.hex_46.Thm_syracuse_descent_coprime_to_six_1556086784_to_1568669696
import Theorems.hex_d3.hex_05.Thm_syracuse_descent_coprime_to_six_1568669696_to_1581252608
import Theorems.hex_41.hex_cb.Thm_syracuse_descent_coprime_to_six_1581252608_to_1593835520
import Theorems.hex_24.hex_d5.Thm_syracuse_descent_coprime_to_six_1593835520_to_1606418432
import Theorems.hex_94.hex_e9.Thm_syracuse_descent_coprime_to_six_1606418432_to_1619001344

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [1241513984, 1619001344); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 1241513984 ≤ n) (hu : n < 1619001344) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 1430257664
  · by_cases hBand2 : n < 1329594368
    · by_cases hBand3 : n < 1279262720
      · by_cases hBand4 : n < 1254096896
        · exact syracuse_descent_coprime_to_six_1241513984_to_1254096896 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1266679808
          · exact syracuse_descent_coprime_to_six_1254096896_to_1266679808 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1266679808_to_1279262720 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1304428544
        · by_cases hBand5 : n < 1291845632
          · exact syracuse_descent_coprime_to_six_1279262720_to_1291845632 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1291845632_to_1304428544 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1317011456
          · exact syracuse_descent_coprime_to_six_1304428544_to_1317011456 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1317011456_to_1329594368 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 1379926016
      · by_cases hBand4 : n < 1354760192
        · by_cases hBand5 : n < 1342177280
          · exact syracuse_descent_coprime_to_six_1329594368_to_1342177280 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1342177280_to_1354760192 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1367343104
          · exact syracuse_descent_coprime_to_six_1354760192_to_1367343104 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1367343104_to_1379926016 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1405091840
        · by_cases hBand5 : n < 1392508928
          · exact syracuse_descent_coprime_to_six_1379926016_to_1392508928 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1392508928_to_1405091840 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1417674752
          · exact syracuse_descent_coprime_to_six_1405091840_to_1417674752 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1417674752_to_1430257664 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 1518338048
    · by_cases hBand3 : n < 1468006400
      · by_cases hBand4 : n < 1442840576
        · exact syracuse_descent_coprime_to_six_1430257664_to_1442840576 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1455423488
          · exact syracuse_descent_coprime_to_six_1442840576_to_1455423488 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1455423488_to_1468006400 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1493172224
        · by_cases hBand5 : n < 1480589312
          · exact syracuse_descent_coprime_to_six_1468006400_to_1480589312 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1480589312_to_1493172224 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1505755136
          · exact syracuse_descent_coprime_to_six_1493172224_to_1505755136 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1505755136_to_1518338048 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 1568669696
      · by_cases hBand4 : n < 1543503872
        · by_cases hBand5 : n < 1530920960
          · exact syracuse_descent_coprime_to_six_1518338048_to_1530920960 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1530920960_to_1543503872 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1556086784
          · exact syracuse_descent_coprime_to_six_1543503872_to_1556086784 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1556086784_to_1568669696 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1593835520
        · by_cases hBand5 : n < 1581252608
          · exact syracuse_descent_coprime_to_six_1568669696_to_1581252608 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1581252608_to_1593835520 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1606418432
          · exact syracuse_descent_coprime_to_six_1593835520_to_1606418432 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1606418432_to_1619001344 n (by omega) (by omega) ho h3
