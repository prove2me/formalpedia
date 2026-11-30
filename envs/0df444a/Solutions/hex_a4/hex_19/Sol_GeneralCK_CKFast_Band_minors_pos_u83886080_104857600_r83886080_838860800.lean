-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r83886080_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-27T11:15:05.562705+00:00
-- url     : https://prove2.me/submissions/f67ab14a-c73c-44c0-ad74-2b205b45032b

import Theorems.hex_c0.hex_5d.Thm_GeneralCK_CKFast_Band_minors_pos_u102236160_104857600_r107479040_119275520
import Theorems.hex_8c.hex_8d.Thm_GeneralCK_CKFast_Band_minors_pos_u102236160_104857600_r83886080_89784320
import Theorems.hex_bb.hex_65.Thm_GeneralCK_CKFast_Band_minors_pos_u102236160_104857600_r89784320_95682560
import Theorems.hex_55.hex_af.Thm_GeneralCK_CKFast_Band_minors_pos_u102236160_104857600_r95682560_107479040
import Theorems.hex_67.hex_9a.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r555745280_602931200
import Theorems.hex_bb.hex_e8.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r602931200_650117120
import Theorems.hex_f8.hex_11.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r650117120_697303040
import Theorems.hex_fc.hex_b6.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r697303040_744488960
import Theorems.hex_5c.hex_1d.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r744488960_791674880
import Theorems.hex_49.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_104857600_r791674880_838860800
import Theorems.hex_47.hex_88.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_86507520_r83886080_95682560
import Theorems.hex_9c.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_86507520_r95682560_107479040
import Theorems.hex_f9.hex_c6.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r107479040_119275520
import Theorems.hex_02.hex_5c.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r119275520_131072000
import Theorems.hex_05.hex_3b.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r131072000_142868480
import Theorems.hex_81.hex_a5.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r142868480_154664960
import Theorems.hex_2c.hex_7e.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r154664960_178257920
import Theorems.hex_aa.hex_98.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r178257920_201850880
import Theorems.hex_e7.hex_36.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_89128960_r201850880_225443840
import Theorems.hex_8b.hex_59.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r225443840_249036800
import Theorems.hex_85.hex_4f.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r249036800_272629760
import Theorems.hex_a9.hex_d6.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r272629760_296222720
import Theorems.hex_56.hex_c2.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r296222720_319815680
import Theorems.hex_2c.hex_60.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r319815680_367001600
import Theorems.hex_31.hex_32.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r367001600_414187520
import Theorems.hex_ea.hex_de.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r414187520_461373440
import Theorems.hex_4f.hex_a6.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r461373440_508559360
import Theorems.hex_1b.hex_76.Thm_GeneralCK_CKFast_Band_minors_pos_u83886080_94371840_r508559360_555745280
import Theorems.hex_4e.hex_72.Thm_GeneralCK_CKFast_Band_minors_pos_u86507520_89128960_r83886080_95682560
import Theorems.hex_9c.hex_30.Thm_GeneralCK_CKFast_Band_minors_pos_u86507520_89128960_r95682560_107479040
import Theorems.hex_84.hex_9f.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_91750400_r83886080_95682560
import Theorems.hex_5b.hex_3e.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_91750400_r95682560_107479040
import Theorems.hex_5d.hex_f5.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r107479040_119275520
import Theorems.hex_47.hex_6c.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r119275520_131072000
import Theorems.hex_91.hex_33.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r131072000_142868480
import Theorems.hex_de.hex_cf.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r142868480_154664960
import Theorems.hex_06.hex_98.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r154664960_166461440
import Theorems.hex_52.hex_dd.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r166461440_178257920
import Theorems.hex_e3.hex_94.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r178257920_201850880
import Theorems.hex_e7.hex_13.Thm_GeneralCK_CKFast_Band_minors_pos_u89128960_94371840_r201850880_225443840
import Theorems.hex_df.hex_fc.Thm_GeneralCK_CKFast_Band_minors_pos_u91750400_94371840_r83886080_95682560
import Theorems.hex_d0.hex_81.Thm_GeneralCK_CKFast_Band_minors_pos_u91750400_94371840_r95682560_107479040
import Theorems.hex_55.hex_b4.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r249036800_272629760
import Theorems.hex_4d.hex_61.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r272629760_296222720
import Theorems.hex_c9.hex_eb.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r296222720_319815680
import Theorems.hex_23.hex_e8.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r319815680_343408640
import Theorems.hex_69.hex_d1.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r343408640_367001600
import Theorems.hex_ff.hex_ad.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r367001600_414187520
import Theorems.hex_88.hex_44.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r414187520_461373440
import Theorems.hex_07.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r461373440_508559360
import Theorems.hex_2a.hex_a1.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_104857600_r508559360_555745280
import Theorems.hex_b1.hex_c3.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_96993280_r107479040_119275520
import Theorems.hex_ec.hex_5d.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_96993280_r83886080_95682560
import Theorems.hex_1c.hex_06.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_96993280_r95682560_107479040
import Theorems.hex_e7.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r119275520_131072000
import Theorems.hex_de.hex_49.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r131072000_142868480
import Theorems.hex_2a.hex_14.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r142868480_154664960
import Theorems.hex_45.hex_c6.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r154664960_166461440
import Theorems.hex_df.hex_f4.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r166461440_178257920
import Theorems.hex_df.hex_a4.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r178257920_201850880
import Theorems.hex_0a.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r201850880_225443840
import Theorems.hex_9d.hex_e3.Thm_GeneralCK_CKFast_Band_minors_pos_u94371840_99614720_r225443840_249036800
import Theorems.hex_c7.hex_a7.Thm_GeneralCK_CKFast_Band_minors_pos_u96993280_99614720_r107479040_119275520
import Theorems.hex_30.hex_48.Thm_GeneralCK_CKFast_Band_minors_pos_u96993280_99614720_r83886080_89784320
import Theorems.hex_2f.hex_25.Thm_GeneralCK_CKFast_Band_minors_pos_u96993280_99614720_r89784320_95682560
import Theorems.hex_6b.hex_b8.Thm_GeneralCK_CKFast_Band_minors_pos_u96993280_99614720_r95682560_107479040
import Theorems.hex_e4.hex_e6.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_102236160_r107479040_119275520
import Theorems.hex_11.hex_bb.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_102236160_r83886080_89784320
import Theorems.hex_a7.hex_e3.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_102236160_r89784320_95682560
import Theorems.hex_4a.hex_6d.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_102236160_r95682560_107479040
import Theorems.hex_e2.hex_e7.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r119275520_131072000
import Theorems.hex_f0.hex_15.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r131072000_142868480
import Theorems.hex_c2.hex_bd.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r142868480_154664960
import Theorems.hex_eb.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r154664960_166461440
import Theorems.hex_2b.hex_3a.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r166461440_178257920
import Theorems.hex_3f.hex_3d.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r178257920_201850880
import Theorems.hex_92.hex_9a.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r201850880_225443840
import Theorems.hex_f8.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u99614720_104857600_r225443840_249036800

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (1/10 : ℝ) (1/8 : ℝ) →
    rho ∈ Set.Icc (1/10 : ℝ) (1 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by
  intro u rho hu hr hr1
  rcases le_or_gt rho (11/20 : ℝ) with h | h
  · have hr : rho ∈ Set.Icc (1/10 : ℝ) (11/20 : ℝ) := ⟨hr.1, h⟩
    rcases le_or_gt rho (13/40 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (13/40 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (17/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (1/10 : ℝ) (17/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (5/32 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (1/10 : ℝ) (5/32 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (33/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/10 : ℝ) (33/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u83886080_86507520_r83886080_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (33/320 : ℝ) (17/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u86507520_89128960_r83886080_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (33/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/10 : ℝ) (33/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u83886080_86507520_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (33/320 : ℝ) (17/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u86507520_89128960_r95682560_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (7/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (17/160 : ℝ) (7/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u89128960_91750400_r83886080_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (7/64 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u91750400_94371840_r83886080_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (7/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (17/160 : ℝ) (7/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u89128960_91750400_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (7/64 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u91750400_94371840_r95682560_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r119275520_131072000 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (37/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/80 : ℝ) (37/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u94371840_96993280_r83886080_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/320 : ℝ) (19/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u96993280_99614720_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u96993280_99614720_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (37/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/80 : ℝ) (37/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u94371840_96993280_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/320 : ℝ) (19/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u96993280_99614720_r95682560_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (39/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/160 : ℝ) (39/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u99614720_102236160_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u99614720_102236160_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/320 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u102236160_104857600_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u102236160_104857600_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (39/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/160 : ℝ) (39/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u99614720_102236160_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/320 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u102236160_104857600_r95682560_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (37/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/80 : ℝ) (37/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u94371840_96993280_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/320 : ℝ) (19/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u96993280_99614720_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (39/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/160 : ℝ) (39/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u99614720_102236160_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/320 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u102236160_104857600_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r119275520_131072000 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (5/32 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r154664960_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r166461440_178257920 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r166461440_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r166461440_178257920 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (17/80 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (43/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (17/80 : ℝ) (43/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r178257920_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r178257920_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (17/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/10 : ℝ) (17/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u83886080_89128960_r201850880_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/160 : ℝ) (9/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u89128960_94371840_r201850880_225443840 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r178257920_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r178257920_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r201850880_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r201850880_225443840 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (43/160 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r249036800_272629760 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/80 : ℝ) (19/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u94371840_99614720_r225443840_249036800 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/160 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u99614720_104857600_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r249036800_272629760 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (13/40 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (7/16 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (13/40 : ℝ) (7/16 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (61/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (13/40 : ℝ) (61/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r296222720_319815680 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r296222720_319815680 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (61/160 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r319815680_367001600 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (131/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/160 : ℝ) (131/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r319815680_343408640 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (131/320 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r343408640_367001600 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (7/16 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (79/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (7/16 : ℝ) (79/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r367001600_414187520 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r367001600_414187520 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (79/160 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r414187520_461373440 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r414187520_461373440 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (11/20 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    rcases le_or_gt rho (31/40 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (11/20 : ℝ) (31/40 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (53/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (11/20 : ℝ) (53/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (97/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (11/20 : ℝ) (97/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r461373440_508559360 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r461373440_508559360 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (97/160 : ℝ) (53/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/10 : ℝ) (9/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u83886080_94371840_r508559360_555745280 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/80 : ℝ) (1/8 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u94371840_104857600_r508559360_555745280 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (53/80 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (23/32 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (53/80 : ℝ) (23/32 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r555745280_602931200 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (23/32 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r602931200_650117120 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (31/40 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (71/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (31/40 : ℝ) (71/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (133/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (31/40 : ℝ) (133/160 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r650117120_697303040 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (133/160 : ℝ) (71/80 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r697303040_744488960 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (71/80 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (151/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (71/80 : ℝ) (151/160 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r744488960_791674880 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (151/160 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u83886080_104857600_r791674880_838860800 u rho hu hr hr1
