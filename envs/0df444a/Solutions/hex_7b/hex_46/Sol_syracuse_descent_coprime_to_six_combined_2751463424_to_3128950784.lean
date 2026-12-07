-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_2751463424_to_3128950784
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:37.288264+00:00
-- url     : https://prove2.me/submissions/b3738ace-89aa-4d24-a9ba-387cdb2602c5

import Theorems.hex_9f.hex_8e.Thm_syracuse_descent_coprime_to_six_2751463424_to_2764046336
import Theorems.hex_d4.hex_5d.Thm_syracuse_descent_coprime_to_six_2764046336_to_2776629248
import Theorems.hex_8c.hex_0b.Thm_syracuse_descent_coprime_to_six_2776629248_to_2789212160
import Theorems.hex_f0.hex_50.Thm_syracuse_descent_coprime_to_six_2789212160_to_2801795072
import Theorems.hex_fd.hex_5e.Thm_syracuse_descent_coprime_to_six_2801795072_to_2814377984
import Theorems.hex_bb.hex_52.Thm_syracuse_descent_coprime_to_six_2814377984_to_2826960896
import Theorems.hex_39.hex_46.Thm_syracuse_descent_coprime_to_six_2826960896_to_2839543808
import Theorems.hex_87.hex_16.Thm_syracuse_descent_coprime_to_six_2839543808_to_2852126720
import Theorems.hex_42.hex_4e.Thm_syracuse_descent_coprime_to_six_2852126720_to_2864709632
import Theorems.hex_90.hex_a2.Thm_syracuse_descent_coprime_to_six_2864709632_to_2877292544
import Theorems.hex_27.hex_aa.Thm_syracuse_descent_coprime_to_six_2877292544_to_2889875456
import Theorems.hex_1a.hex_49.Thm_syracuse_descent_coprime_to_six_2889875456_to_2902458368
import Theorems.hex_ed.hex_b5.Thm_syracuse_descent_coprime_to_six_2902458368_to_2915041280
import Theorems.hex_97.hex_c2.Thm_syracuse_descent_coprime_to_six_2915041280_to_2927624192
import Theorems.hex_53.hex_6f.Thm_syracuse_descent_coprime_to_six_2927624192_to_2940207104
import Theorems.hex_f0.hex_89.Thm_syracuse_descent_coprime_to_six_2940207104_to_2952790016
import Theorems.hex_01.hex_cf.Thm_syracuse_descent_coprime_to_six_2952790016_to_2965372928
import Theorems.hex_37.hex_b8.Thm_syracuse_descent_coprime_to_six_2965372928_to_2977955840
import Theorems.hex_30.hex_43.Thm_syracuse_descent_coprime_to_six_2977955840_to_2990538752
import Theorems.hex_10.hex_11.Thm_syracuse_descent_coprime_to_six_2990538752_to_3003121664
import Theorems.hex_1d.hex_2d.Thm_syracuse_descent_coprime_to_six_3003121664_to_3015704576
import Theorems.hex_9c.hex_83.Thm_syracuse_descent_coprime_to_six_3015704576_to_3028287488
import Theorems.hex_1d.hex_13.Thm_syracuse_descent_coprime_to_six_3028287488_to_3040870400
import Theorems.hex_5b.hex_b7.Thm_syracuse_descent_coprime_to_six_3040870400_to_3053453312
import Theorems.hex_7a.hex_16.Thm_syracuse_descent_coprime_to_six_3053453312_to_3066036224
import Theorems.hex_cf.hex_e0.Thm_syracuse_descent_coprime_to_six_3066036224_to_3078619136
import Theorems.hex_69.hex_40.Thm_syracuse_descent_coprime_to_six_3078619136_to_3091202048
import Theorems.hex_44.hex_49.Thm_syracuse_descent_coprime_to_six_3091202048_to_3103784960
import Theorems.hex_b5.hex_5a.Thm_syracuse_descent_coprime_to_six_3103784960_to_3116367872
import Theorems.hex_19.hex_90.Thm_syracuse_descent_coprime_to_six_3116367872_to_3128950784

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [2751463424, 3128950784); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 2751463424 ≤ n) (hu : n < 3128950784) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 2940207104
  · by_cases hBand2 : n < 2839543808
    · by_cases hBand3 : n < 2789212160
      · by_cases hBand4 : n < 2764046336
        · exact syracuse_descent_coprime_to_six_2751463424_to_2764046336 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2776629248
          · exact syracuse_descent_coprime_to_six_2764046336_to_2776629248 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2776629248_to_2789212160 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2814377984
        · by_cases hBand5 : n < 2801795072
          · exact syracuse_descent_coprime_to_six_2789212160_to_2801795072 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2801795072_to_2814377984 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2826960896
          · exact syracuse_descent_coprime_to_six_2814377984_to_2826960896 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2826960896_to_2839543808 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 2889875456
      · by_cases hBand4 : n < 2864709632
        · by_cases hBand5 : n < 2852126720
          · exact syracuse_descent_coprime_to_six_2839543808_to_2852126720 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2852126720_to_2864709632 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2877292544
          · exact syracuse_descent_coprime_to_six_2864709632_to_2877292544 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2877292544_to_2889875456 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2915041280
        · by_cases hBand5 : n < 2902458368
          · exact syracuse_descent_coprime_to_six_2889875456_to_2902458368 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2902458368_to_2915041280 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2927624192
          · exact syracuse_descent_coprime_to_six_2915041280_to_2927624192 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2927624192_to_2940207104 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 3028287488
    · by_cases hBand3 : n < 2977955840
      · by_cases hBand4 : n < 2952790016
        · exact syracuse_descent_coprime_to_six_2940207104_to_2952790016 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2965372928
          · exact syracuse_descent_coprime_to_six_2952790016_to_2965372928 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2965372928_to_2977955840 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3003121664
        · by_cases hBand5 : n < 2990538752
          · exact syracuse_descent_coprime_to_six_2977955840_to_2990538752 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2990538752_to_3003121664 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3015704576
          · exact syracuse_descent_coprime_to_six_3003121664_to_3015704576 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3015704576_to_3028287488 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 3078619136
      · by_cases hBand4 : n < 3053453312
        · by_cases hBand5 : n < 3040870400
          · exact syracuse_descent_coprime_to_six_3028287488_to_3040870400 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3040870400_to_3053453312 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3066036224
          · exact syracuse_descent_coprime_to_six_3053453312_to_3066036224 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3066036224_to_3078619136 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3103784960
        · by_cases hBand5 : n < 3091202048
          · exact syracuse_descent_coprime_to_six_3078619136_to_3091202048 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3091202048_to_3103784960 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3116367872
          · exact syracuse_descent_coprime_to_six_3103784960_to_3116367872 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3116367872_to_3128950784 n (by omega) (by omega) ho h3
