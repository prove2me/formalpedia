-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:25.785613+00:00
-- url     : https://prove2.me/submissions/5b068437-80fa-427e-9744-a335dea0349e

import Theorems.hex_52.hex_f5.Thm_syracuse_descent_coprime_to_six_1619001344_to_1631584256
import Theorems.hex_d1.hex_5a.Thm_syracuse_descent_coprime_to_six_1631584256_to_1644167168
import Theorems.hex_17.hex_90.Thm_syracuse_descent_coprime_to_six_1644167168_to_1656750080
import Theorems.hex_99.hex_4e.Thm_syracuse_descent_coprime_to_six_1656750080_to_1669332992
import Theorems.hex_02.hex_25.Thm_syracuse_descent_coprime_to_six_1669332992_to_1681915904
import Theorems.hex_c3.hex_e6.Thm_syracuse_descent_coprime_to_six_1681915904_to_1694498816
import Theorems.hex_b7.hex_b3.Thm_syracuse_descent_coprime_to_six_1694498816_to_1707081728
import Theorems.hex_7c.hex_d2.Thm_syracuse_descent_coprime_to_six_1707081728_to_1719664640
import Theorems.hex_ce.hex_81.Thm_syracuse_descent_coprime_to_six_1719664640_to_1732247552
import Theorems.hex_d7.hex_fb.Thm_syracuse_descent_coprime_to_six_1732247552_to_1744830464
import Theorems.hex_df.hex_2a.Thm_syracuse_descent_coprime_to_six_1744830464_to_1757413376
import Theorems.hex_0c.hex_5a.Thm_syracuse_descent_coprime_to_six_1757413376_to_1769996288
import Theorems.hex_7e.hex_fa.Thm_syracuse_descent_coprime_to_six_1769996288_to_1782579200
import Theorems.hex_81.hex_91.Thm_syracuse_descent_coprime_to_six_1782579200_to_1795162112
import Theorems.hex_0e.hex_39.Thm_syracuse_descent_coprime_to_six_1795162112_to_1807745024
import Theorems.hex_21.hex_a6.Thm_syracuse_descent_coprime_to_six_1807745024_to_1820327936
import Theorems.hex_0a.hex_09.Thm_syracuse_descent_coprime_to_six_1820327936_to_1832910848
import Theorems.hex_eb.hex_22.Thm_syracuse_descent_coprime_to_six_1832910848_to_1845493760
import Theorems.hex_ec.hex_ad.Thm_syracuse_descent_coprime_to_six_1845493760_to_1858076672
import Theorems.hex_5a.hex_c8.Thm_syracuse_descent_coprime_to_six_1858076672_to_1870659584
import Theorems.hex_8c.hex_ca.Thm_syracuse_descent_coprime_to_six_1870659584_to_1883242496
import Theorems.hex_e1.hex_f6.Thm_syracuse_descent_coprime_to_six_1883242496_to_1895825408
import Theorems.hex_9e.hex_15.Thm_syracuse_descent_coprime_to_six_1895825408_to_1908408320
import Theorems.hex_3a.hex_3e.Thm_syracuse_descent_coprime_to_six_1908408320_to_1920991232
import Theorems.hex_c4.hex_64.Thm_syracuse_descent_coprime_to_six_1920991232_to_1933574144
import Theorems.hex_54.hex_ff.Thm_syracuse_descent_coprime_to_six_1933574144_to_1946157056
import Theorems.hex_7b.hex_35.Thm_syracuse_descent_coprime_to_six_1946157056_to_1958739968
import Theorems.hex_c7.hex_e7.Thm_syracuse_descent_coprime_to_six_1958739968_to_1971322880
import Theorems.hex_44.hex_ea.Thm_syracuse_descent_coprime_to_six_1971322880_to_1983905792
import Theorems.hex_a5.hex_fc.Thm_syracuse_descent_coprime_to_six_1983905792_to_1996488704

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [1619001344, 1996488704); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 1619001344 ≤ n) (hu : n < 1996488704) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 1807745024
  · by_cases hBand2 : n < 1707081728
    · by_cases hBand3 : n < 1656750080
      · by_cases hBand4 : n < 1631584256
        · exact syracuse_descent_coprime_to_six_1619001344_to_1631584256 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1644167168
          · exact syracuse_descent_coprime_to_six_1631584256_to_1644167168 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1644167168_to_1656750080 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1681915904
        · by_cases hBand5 : n < 1669332992
          · exact syracuse_descent_coprime_to_six_1656750080_to_1669332992 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1669332992_to_1681915904 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1694498816
          · exact syracuse_descent_coprime_to_six_1681915904_to_1694498816 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1694498816_to_1707081728 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 1757413376
      · by_cases hBand4 : n < 1732247552
        · by_cases hBand5 : n < 1719664640
          · exact syracuse_descent_coprime_to_six_1707081728_to_1719664640 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1719664640_to_1732247552 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1744830464
          · exact syracuse_descent_coprime_to_six_1732247552_to_1744830464 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1744830464_to_1757413376 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1782579200
        · by_cases hBand5 : n < 1769996288
          · exact syracuse_descent_coprime_to_six_1757413376_to_1769996288 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1769996288_to_1782579200 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1795162112
          · exact syracuse_descent_coprime_to_six_1782579200_to_1795162112 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1795162112_to_1807745024 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 1895825408
    · by_cases hBand3 : n < 1845493760
      · by_cases hBand4 : n < 1820327936
        · exact syracuse_descent_coprime_to_six_1807745024_to_1820327936 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1832910848
          · exact syracuse_descent_coprime_to_six_1820327936_to_1832910848 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1832910848_to_1845493760 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1870659584
        · by_cases hBand5 : n < 1858076672
          · exact syracuse_descent_coprime_to_six_1845493760_to_1858076672 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1858076672_to_1870659584 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1883242496
          · exact syracuse_descent_coprime_to_six_1870659584_to_1883242496 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1883242496_to_1895825408 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 1946157056
      · by_cases hBand4 : n < 1920991232
        · by_cases hBand5 : n < 1908408320
          · exact syracuse_descent_coprime_to_six_1895825408_to_1908408320 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1908408320_to_1920991232 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1933574144
          · exact syracuse_descent_coprime_to_six_1920991232_to_1933574144 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1933574144_to_1946157056 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 1971322880
        · by_cases hBand5 : n < 1958739968
          · exact syracuse_descent_coprime_to_six_1946157056_to_1958739968 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1958739968_to_1971322880 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 1983905792
          · exact syracuse_descent_coprime_to_six_1971322880_to_1983905792 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_1983905792_to_1996488704 n (by omega) (by omega) ho h3
