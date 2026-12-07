-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_5771362304_to_6148849664
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:42:09.213583+00:00
-- url     : https://prove2.me/submissions/831c4c3e-b716-4d9c-b744-0a0a53aaffc6

import Theorems.hex_98.hex_51.Thm_syracuse_descent_coprime_to_six_5771362304_to_5783945216
import Theorems.hex_0a.hex_de.Thm_syracuse_descent_coprime_to_six_5783945216_to_5796528128
import Theorems.hex_b4.hex_07.Thm_syracuse_descent_coprime_to_six_5796528128_to_5809111040
import Theorems.hex_2a.hex_17.Thm_syracuse_descent_coprime_to_six_5809111040_to_5821693952
import Theorems.hex_cb.hex_aa.Thm_syracuse_descent_coprime_to_six_5821693952_to_5834276864
import Theorems.hex_b5.hex_b3.Thm_syracuse_descent_coprime_to_six_5834276864_to_5846859776
import Theorems.hex_5d.hex_c5.Thm_syracuse_descent_coprime_to_six_5846859776_to_5859442688
import Theorems.hex_f9.hex_db.Thm_syracuse_descent_coprime_to_six_5859442688_to_5872025600
import Theorems.hex_36.hex_ec.Thm_syracuse_descent_coprime_to_six_5872025600_to_5884608512
import Theorems.hex_eb.hex_cf.Thm_syracuse_descent_coprime_to_six_5884608512_to_5897191424
import Theorems.hex_05.hex_82.Thm_syracuse_descent_coprime_to_six_5897191424_to_5909774336
import Theorems.hex_bd.hex_bc.Thm_syracuse_descent_coprime_to_six_5909774336_to_5922357248
import Theorems.hex_0e.hex_e4.Thm_syracuse_descent_coprime_to_six_5922357248_to_5934940160
import Theorems.hex_11.hex_4b.Thm_syracuse_descent_coprime_to_six_5934940160_to_5947523072
import Theorems.hex_3f.hex_7f.Thm_syracuse_descent_coprime_to_six_5947523072_to_5960105984
import Theorems.hex_7c.hex_8f.Thm_syracuse_descent_coprime_to_six_5960105984_to_5972688896
import Theorems.hex_45.hex_74.Thm_syracuse_descent_coprime_to_six_5972688896_to_5985271808
import Theorems.hex_5e.hex_29.Thm_syracuse_descent_coprime_to_six_5985271808_to_5997854720
import Theorems.hex_46.hex_e7.Thm_syracuse_descent_coprime_to_six_5997854720_to_6010437632
import Theorems.hex_db.hex_35.Thm_syracuse_descent_coprime_to_six_6010437632_to_6023020544
import Theorems.hex_12.hex_dc.Thm_syracuse_descent_coprime_to_six_6023020544_to_6035603456
import Theorems.hex_e5.hex_29.Thm_syracuse_descent_coprime_to_six_6035603456_to_6048186368
import Theorems.hex_fc.hex_3a.Thm_syracuse_descent_coprime_to_six_6048186368_to_6060769280
import Theorems.hex_8c.hex_8e.Thm_syracuse_descent_coprime_to_six_6060769280_to_6073352192
import Theorems.hex_fa.hex_22.Thm_syracuse_descent_coprime_to_six_6073352192_to_6085935104
import Theorems.hex_dc.hex_43.Thm_syracuse_descent_coprime_to_six_6085935104_to_6098518016
import Theorems.hex_b5.hex_a1.Thm_syracuse_descent_coprime_to_six_6098518016_to_6111100928
import Theorems.hex_09.hex_cc.Thm_syracuse_descent_coprime_to_six_6111100928_to_6123683840
import Theorems.hex_b3.hex_3a.Thm_syracuse_descent_coprime_to_six_6123683840_to_6136266752
import Theorems.hex_54.hex_0e.Thm_syracuse_descent_coprime_to_six_6136266752_to_6148849664

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [5771362304, 6148849664); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 5771362304 ≤ n) (hu : n < 6148849664) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 5960105984
  · by_cases hBand2 : n < 5859442688
    · by_cases hBand3 : n < 5809111040
      · by_cases hBand4 : n < 5783945216
        · exact syracuse_descent_coprime_to_six_5771362304_to_5783945216 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5796528128
          · exact syracuse_descent_coprime_to_six_5783945216_to_5796528128 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5796528128_to_5809111040 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5834276864
        · by_cases hBand5 : n < 5821693952
          · exact syracuse_descent_coprime_to_six_5809111040_to_5821693952 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5821693952_to_5834276864 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5846859776
          · exact syracuse_descent_coprime_to_six_5834276864_to_5846859776 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5846859776_to_5859442688 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 5909774336
      · by_cases hBand4 : n < 5884608512
        · by_cases hBand5 : n < 5872025600
          · exact syracuse_descent_coprime_to_six_5859442688_to_5872025600 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5872025600_to_5884608512 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5897191424
          · exact syracuse_descent_coprime_to_six_5884608512_to_5897191424 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5897191424_to_5909774336 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5934940160
        · by_cases hBand5 : n < 5922357248
          · exact syracuse_descent_coprime_to_six_5909774336_to_5922357248 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5922357248_to_5934940160 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5947523072
          · exact syracuse_descent_coprime_to_six_5934940160_to_5947523072 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5947523072_to_5960105984 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 6048186368
    · by_cases hBand3 : n < 5997854720
      · by_cases hBand4 : n < 5972688896
        · exact syracuse_descent_coprime_to_six_5960105984_to_5972688896 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5985271808
          · exact syracuse_descent_coprime_to_six_5972688896_to_5985271808 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5985271808_to_5997854720 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 6023020544
        · by_cases hBand5 : n < 6010437632
          · exact syracuse_descent_coprime_to_six_5997854720_to_6010437632 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6010437632_to_6023020544 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 6035603456
          · exact syracuse_descent_coprime_to_six_6023020544_to_6035603456 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6035603456_to_6048186368 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 6098518016
      · by_cases hBand4 : n < 6073352192
        · by_cases hBand5 : n < 6060769280
          · exact syracuse_descent_coprime_to_six_6048186368_to_6060769280 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6060769280_to_6073352192 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 6085935104
          · exact syracuse_descent_coprime_to_six_6073352192_to_6085935104 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6085935104_to_6098518016 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 6123683840
        · by_cases hBand5 : n < 6111100928
          · exact syracuse_descent_coprime_to_six_6098518016_to_6111100928 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6111100928_to_6123683840 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 6136266752
          · exact syracuse_descent_coprime_to_six_6123683840_to_6136266752 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_6136266752_to_6148849664 n (by omega) (by omega) ho h3
