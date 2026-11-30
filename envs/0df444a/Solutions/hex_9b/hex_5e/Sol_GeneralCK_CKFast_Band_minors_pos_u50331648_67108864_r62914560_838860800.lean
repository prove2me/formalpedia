-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r62914560_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-27T11:28:06.58615+00:00
-- url     : https://prove2.me/submissions/ad06ffb6-f6e1-4574-98ff-de068f901d65

import Theorems.hex_a0.hex_e4.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_52428800_r62914560_75038720
import Theorems.hex_aa.hex_fb.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_52428800_r75038720_87162880
import Theorems.hex_60.hex_cc.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r111411200_123535360
import Theorems.hex_4f.hex_1f.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r123535360_135659520
import Theorems.hex_d5.hex_2b.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r135659520_159907840
import Theorems.hex_d1.hex_4a.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r159907840_184156160
import Theorems.hex_ed.hex_c2.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r87162880_99287040
import Theorems.hex_40.hex_b8.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_54525952_r99287040_111411200
import Theorems.hex_29.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r184156160_208404480
import Theorems.hex_35.hex_50.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r208404480_232652800
import Theorems.hex_a4.hex_24.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r232652800_256901120
import Theorems.hex_41.hex_b6.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r256901120_305397760
import Theorems.hex_63.hex_00.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r305397760_353894400
import Theorems.hex_eb.hex_f1.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_58720256_r353894400_402391040
import Theorems.hex_57.hex_04.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r402391040_450887680
import Theorems.hex_27.hex_50.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r450887680_499384320
import Theorems.hex_43.hex_39.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r499384320_547880960
import Theorems.hex_9b.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r547880960_596377600
import Theorems.hex_d8.hex_15.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r596377600_644874240
import Theorems.hex_ad.hex_51.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r644874240_741867520
import Theorems.hex_1a.hex_90.Thm_GeneralCK_CKFast_Band_minors_pos_u50331648_67108864_r741867520_838860800
import Theorems.hex_d9.hex_d8.Thm_GeneralCK_CKFast_Band_minors_pos_u52428800_54525952_r62914560_75038720
import Theorems.hex_65.hex_33.Thm_GeneralCK_CKFast_Band_minors_pos_u52428800_54525952_r75038720_87162880
import Theorems.hex_f3.hex_20.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_56623104_r62914560_75038720
import Theorems.hex_5a.hex_93.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_56623104_r75038720_87162880
import Theorems.hex_2f.hex_fb.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r111411200_123535360
import Theorems.hex_07.hex_79.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r123535360_135659520
import Theorems.hex_d7.hex_b9.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r135659520_159907840
import Theorems.hex_7f.hex_69.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r159907840_184156160
import Theorems.hex_03.hex_34.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r87162880_99287040
import Theorems.hex_6a.hex_6d.Thm_GeneralCK_CKFast_Band_minors_pos_u54525952_58720256_r99287040_111411200
import Theorems.hex_93.hex_1e.Thm_GeneralCK_CKFast_Band_minors_pos_u56623104_58720256_r62914560_75038720
import Theorems.hex_5b.hex_49.Thm_GeneralCK_CKFast_Band_minors_pos_u56623104_58720256_r75038720_87162880
import Theorems.hex_17.hex_d2.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_60817408_r62914560_75038720
import Theorems.hex_f8.hex_5b.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_60817408_r75038720_87162880
import Theorems.hex_26.hex_89.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r111411200_123535360
import Theorems.hex_3e.hex_f5.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r123535360_135659520
import Theorems.hex_6e.hex_b2.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r135659520_159907840
import Theorems.hex_6f.hex_44.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r159907840_184156160
import Theorems.hex_c2.hex_b8.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r87162880_99287040
import Theorems.hex_96.hex_46.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_62914560_r99287040_111411200
import Theorems.hex_f3.hex_44.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r184156160_208404480
import Theorems.hex_60.hex_3b.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r208404480_232652800
import Theorems.hex_95.hex_de.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r232652800_256901120
import Theorems.hex_32.hex_f9.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r256901120_305397760
import Theorems.hex_b0.hex_d3.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r305397760_353894400
import Theorems.hex_38.hex_70.Thm_GeneralCK_CKFast_Band_minors_pos_u58720256_67108864_r353894400_402391040
import Theorems.hex_4b.hex_fa.Thm_GeneralCK_CKFast_Band_minors_pos_u60817408_62914560_r62914560_75038720
import Theorems.hex_9b.hex_3e.Thm_GeneralCK_CKFast_Band_minors_pos_u60817408_62914560_r75038720_87162880
import Theorems.hex_f2.hex_4e.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_65011712_r62914560_75038720
import Theorems.hex_e9.hex_fb.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_65011712_r75038720_87162880
import Theorems.hex_5c.hex_47.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r111411200_123535360
import Theorems.hex_30.hex_82.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r123535360_135659520
import Theorems.hex_00.hex_d9.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r135659520_159907840
import Theorems.hex_47.hex_84.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r159907840_184156160
import Theorems.hex_58.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r87162880_99287040
import Theorems.hex_bd.hex_d2.Thm_GeneralCK_CKFast_Band_minors_pos_u62914560_67108864_r99287040_111411200
import Theorems.hex_a2.hex_37.Thm_GeneralCK_CKFast_Band_minors_pos_u65011712_67108864_r62914560_68976640
import Theorems.hex_b9.hex_33.Thm_GeneralCK_CKFast_Band_minors_pos_u65011712_67108864_r68976640_75038720
import Theorems.hex_2b.hex_a6.Thm_GeneralCK_CKFast_Band_minors_pos_u65011712_67108864_r75038720_87162880

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (3/50 : ℝ) (2/25 : ℝ) →
    rho ∈ Set.Icc (3/40 : ℝ) (1 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by
  intro u rho hu hr hr1
  rcases le_or_gt rho (43/80 : ℝ) with h | h
  · have hr : rho ∈ Set.Icc (3/40 : ℝ) (43/80 : ℝ) := ⟨hr.1, h⟩
    rcases le_or_gt rho (49/160 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (49/160 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (61/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (3/40 : ℝ) (61/320 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (17/128 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (3/40 : ℝ) (17/128 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (133/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (3/40 : ℝ) (133/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (13/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/50 : ℝ) (13/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (1/16 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/50 : ℝ) (1/16 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u50331648_52428800_r62914560_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (1/16 : ℝ) (13/200 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u52428800_54525952_r62914560_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (1/16 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/50 : ℝ) (1/16 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u50331648_52428800_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (1/16 : ℝ) (13/200 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u52428800_54525952_r75038720_87162880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (13/200 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (27/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/200 : ℝ) (27/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u54525952_56623104_r62914560_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (27/400 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u56623104_58720256_r62914560_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (27/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/200 : ℝ) (27/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u54525952_56623104_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (27/400 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u56623104_58720256_r75038720_87162880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (13/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/50 : ℝ) (13/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r99287040_111411200 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (13/200 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r99287040_111411200 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (133/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (3/40 : ℝ) (133/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (3/40 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (7/100 : ℝ) (3/40 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (29/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (7/100 : ℝ) (29/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u58720256_60817408_r62914560_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (29/400 : ℝ) (3/40 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u60817408_62914560_r62914560_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (29/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (7/100 : ℝ) (29/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u58720256_60817408_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (29/400 : ℝ) (3/40 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u60817408_62914560_r75038720_87162880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (3/40 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (31/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/40 : ℝ) (31/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u62914560_65011712_r62914560_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (31/400 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u65011712_67108864_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u65011712_67108864_r68976640_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (31/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/40 : ℝ) (31/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u62914560_65011712_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (31/400 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u65011712_67108864_r75038720_87162880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (3/40 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (7/100 : ℝ) (3/40 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r99287040_111411200 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (3/40 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r99287040_111411200 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (17/128 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (207/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/128 : ℝ) (207/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (13/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/50 : ℝ) (13/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r123535360_135659520 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (13/200 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r123535360_135659520 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (207/1280 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (13/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/50 : ℝ) (13/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r135659520_159907840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (13/200 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r135659520_159907840 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (207/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/128 : ℝ) (207/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (3/40 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (7/100 : ℝ) (3/40 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r123535360_135659520 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (3/40 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r123535360_135659520 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (207/1280 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (3/40 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (7/100 : ℝ) (3/40 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r135659520_159907840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (3/40 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r135659520_159907840 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (61/320 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (159/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (61/320 : ℝ) (159/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (281/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/320 : ℝ) (281/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (13/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/50 : ℝ) (13/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u50331648_54525952_r159907840_184156160 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (13/200 : ℝ) (7/100 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u54525952_58720256_r159907840_184156160 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (281/1280 : ℝ) (159/640 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r184156160_208404480 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (281/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/320 : ℝ) (281/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (3/40 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (7/100 : ℝ) (3/40 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u58720256_62914560_r159907840_184156160 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (3/40 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u62914560_67108864_r159907840_184156160 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (281/1280 : ℝ) (159/640 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r184156160_208404480 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (159/640 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (71/256 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (159/640 : ℝ) (71/256 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r208404480_232652800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (71/256 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r232652800_256901120 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (71/256 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (159/640 : ℝ) (71/256 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r208404480_232652800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (71/256 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r232652800_256901120 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (49/160 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (27/64 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (49/160 : ℝ) (27/64 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (233/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (49/160 : ℝ) (233/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r256901120_305397760 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r256901120_305397760 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (233/640 : ℝ) (27/64 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r305397760_353894400 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r305397760_353894400 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (27/64 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (307/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (27/64 : ℝ) (307/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (7/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/50 : ℝ) (7/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u50331648_58720256_r353894400_402391040 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (7/100 : ℝ) (2/25 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u58720256_67108864_r353894400_402391040 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (307/640 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r402391040_450887680 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (43/80 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    rcases le_or_gt rho (123/160 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (43/80 : ℝ) (123/160 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (209/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (43/80 : ℝ) (209/320 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (381/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (43/80 : ℝ) (381/640 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r450887680_499384320 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (381/640 : ℝ) (209/320 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r499384320_547880960 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (209/320 : ℝ) (123/160 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (91/128 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (209/320 : ℝ) (91/128 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r547880960_596377600 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (91/128 : ℝ) (123/160 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r596377600_644874240 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (123/160 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (283/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (123/160 : ℝ) (283/320 : ℝ) := ⟨hr.1, h⟩
        exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r644874240_741867520 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (283/320 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
        exact GeneralCK.CKFast.Band.minors_pos_u50331648_67108864_r741867520_838860800 u rho hu hr hr1
