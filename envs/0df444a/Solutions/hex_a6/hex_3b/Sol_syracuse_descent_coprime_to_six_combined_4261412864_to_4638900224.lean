-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_4261412864_to_4638900224
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:51.564486+00:00
-- url     : https://prove2.me/submissions/41c584e8-d7ae-4498-b31a-939a9e66e269

import Theorems.hex_fb.hex_3d.Thm_syracuse_descent_coprime_to_six_4261412864_to_4273995776
import Theorems.hex_a0.hex_9d.Thm_syracuse_descent_coprime_to_six_4273995776_to_4286578688
import Theorems.hex_db.hex_a8.Thm_syracuse_descent_coprime_to_six_4286578688_to_4299161600
import Theorems.hex_5a.hex_b1.Thm_syracuse_descent_coprime_to_six_4299161600_to_4311744512
import Theorems.hex_88.hex_4b.Thm_syracuse_descent_coprime_to_six_4311744512_to_4324327424
import Theorems.hex_a2.hex_2b.Thm_syracuse_descent_coprime_to_six_4324327424_to_4336910336
import Theorems.hex_48.hex_2d.Thm_syracuse_descent_coprime_to_six_4336910336_to_4349493248
import Theorems.hex_69.hex_fe.Thm_syracuse_descent_coprime_to_six_4349493248_to_4362076160
import Theorems.hex_61.hex_13.Thm_syracuse_descent_coprime_to_six_4362076160_to_4374659072
import Theorems.hex_05.hex_c4.Thm_syracuse_descent_coprime_to_six_4374659072_to_4387241984
import Theorems.hex_c4.hex_eb.Thm_syracuse_descent_coprime_to_six_4387241984_to_4399824896
import Theorems.hex_72.hex_1a.Thm_syracuse_descent_coprime_to_six_4399824896_to_4412407808
import Theorems.hex_de.hex_91.Thm_syracuse_descent_coprime_to_six_4412407808_to_4424990720
import Theorems.hex_e4.hex_6b.Thm_syracuse_descent_coprime_to_six_4424990720_to_4437573632
import Theorems.hex_f1.hex_d8.Thm_syracuse_descent_coprime_to_six_4437573632_to_4450156544
import Theorems.hex_81.hex_9c.Thm_syracuse_descent_coprime_to_six_4450156544_to_4462739456
import Theorems.hex_1a.hex_24.Thm_syracuse_descent_coprime_to_six_4462739456_to_4475322368
import Theorems.hex_a7.hex_c8.Thm_syracuse_descent_coprime_to_six_4475322368_to_4487905280
import Theorems.hex_14.hex_2c.Thm_syracuse_descent_coprime_to_six_4487905280_to_4500488192
import Theorems.hex_9b.hex_e1.Thm_syracuse_descent_coprime_to_six_4500488192_to_4513071104
import Theorems.hex_36.hex_38.Thm_syracuse_descent_coprime_to_six_4513071104_to_4525654016
import Theorems.hex_50.hex_da.Thm_syracuse_descent_coprime_to_six_4525654016_to_4538236928
import Theorems.hex_32.hex_5b.Thm_syracuse_descent_coprime_to_six_4538236928_to_4550819840
import Theorems.hex_5c.hex_20.Thm_syracuse_descent_coprime_to_six_4550819840_to_4563402752
import Theorems.hex_28.hex_ae.Thm_syracuse_descent_coprime_to_six_4563402752_to_4575985664
import Theorems.hex_b9.hex_c7.Thm_syracuse_descent_coprime_to_six_4575985664_to_4588568576
import Theorems.hex_c3.hex_59.Thm_syracuse_descent_coprime_to_six_4588568576_to_4601151488
import Theorems.hex_71.hex_f7.Thm_syracuse_descent_coprime_to_six_4601151488_to_4613734400
import Theorems.hex_93.hex_3d.Thm_syracuse_descent_coprime_to_six_4613734400_to_4626317312
import Theorems.hex_84.hex_cb.Thm_syracuse_descent_coprime_to_six_4626317312_to_4638900224

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [4261412864, 4638900224); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 4261412864 ≤ n) (hu : n < 4638900224) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 4450156544
  · by_cases hBand2 : n < 4349493248
    · by_cases hBand3 : n < 4299161600
      · by_cases hBand4 : n < 4273995776
        · exact syracuse_descent_coprime_to_six_4261412864_to_4273995776 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4286578688
          · exact syracuse_descent_coprime_to_six_4273995776_to_4286578688 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4286578688_to_4299161600 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4324327424
        · by_cases hBand5 : n < 4311744512
          · exact syracuse_descent_coprime_to_six_4299161600_to_4311744512 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4311744512_to_4324327424 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4336910336
          · exact syracuse_descent_coprime_to_six_4324327424_to_4336910336 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4336910336_to_4349493248 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4399824896
      · by_cases hBand4 : n < 4374659072
        · by_cases hBand5 : n < 4362076160
          · exact syracuse_descent_coprime_to_six_4349493248_to_4362076160 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4362076160_to_4374659072 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4387241984
          · exact syracuse_descent_coprime_to_six_4374659072_to_4387241984 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4387241984_to_4399824896 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4424990720
        · by_cases hBand5 : n < 4412407808
          · exact syracuse_descent_coprime_to_six_4399824896_to_4412407808 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4412407808_to_4424990720 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4437573632
          · exact syracuse_descent_coprime_to_six_4424990720_to_4437573632 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4437573632_to_4450156544 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 4538236928
    · by_cases hBand3 : n < 4487905280
      · by_cases hBand4 : n < 4462739456
        · exact syracuse_descent_coprime_to_six_4450156544_to_4462739456 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4475322368
          · exact syracuse_descent_coprime_to_six_4462739456_to_4475322368 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4475322368_to_4487905280 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4513071104
        · by_cases hBand5 : n < 4500488192
          · exact syracuse_descent_coprime_to_six_4487905280_to_4500488192 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4500488192_to_4513071104 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4525654016
          · exact syracuse_descent_coprime_to_six_4513071104_to_4525654016 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4525654016_to_4538236928 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4588568576
      · by_cases hBand4 : n < 4563402752
        · by_cases hBand5 : n < 4550819840
          · exact syracuse_descent_coprime_to_six_4538236928_to_4550819840 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4550819840_to_4563402752 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4575985664
          · exact syracuse_descent_coprime_to_six_4563402752_to_4575985664 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4575985664_to_4588568576 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4613734400
        · by_cases hBand5 : n < 4601151488
          · exact syracuse_descent_coprime_to_six_4588568576_to_4601151488 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4601151488_to_4613734400 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4626317312
          · exact syracuse_descent_coprime_to_six_4613734400_to_4626317312 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4626317312_to_4638900224 n (by omega) (by omega) ho h3
