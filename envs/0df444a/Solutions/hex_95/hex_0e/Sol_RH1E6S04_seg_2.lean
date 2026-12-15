-- Prove2me | solution 2 for RH1E6S04.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.604717+00:00
-- url     : https://prove2.me/submissions/d8391277-2324-4e10-8520-8432ffffbb50

import Definitions.hex_3e.hex_79.Def_ArdaRH65K_DlvpTheta
import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_6f.hex_34.Def_ArdaRH65K_RS4_Sound
import Definitions.hex_85.hex_b3.Def_ArdaRH65K_RS5_Band
import Definitions.hex_d6.hex_40.Def_ArdaRH65K_RS5_Sound
import Definitions.hex_84.hex_73.Def_ArdaRH65K_RS5_Z
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_7b.hex_b2.Def_ArdaRH65K_RS_B2
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3
import Definitions.hex_36.hex_65.Def_ArdaRH65K_RS_B3Sharp
import Definitions.hex_be.hex_37.Def_ArdaRH65K_RS_C0
import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_f3.hex_3d.Def_ArdaRS_Band
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_a0.hex_9c.Def_ArdaRS_Dyadic
import Definitions.hex_f5.hex_55.Def_ArdaRS_DyadicOps
import Definitions.hex_de.hex_af.Def_ArdaRS_Evaluator
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_7d.hex_e3.Thm_RH1E6S04_group_000
import Theorems.hex_7a.hex_28.Thm_RH1E6S04_group_001
import Theorems.hex_60.hex_b1.Thm_RH1E6S04_group_002
import Theorems.hex_81.hex_02.Thm_RH1E6S04_group_003
import Theorems.hex_f4.hex_ca.Thm_RH1E6S04_group_004
import Theorems.hex_51.hex_be.Thm_RH1E6S04_group_005
import Theorems.hex_23.hex_21.Thm_RH1E6S04_group_006
import Theorems.hex_dc.hex_ff.Thm_RH1E6S04_group_007
import Theorems.hex_b3.hex_fe.Thm_RH1E6S04_group_008
import Theorems.hex_b2.hex_02.Thm_RH1E6S04_group_009
import Theorems.hex_7c.hex_a6.Thm_RH1E6S04_group_010
import Theorems.hex_a6.hex_c2.Thm_RH1E6S04_group_011
import Theorems.hex_06.hex_63.Thm_RH1E6S04_group_012
import Theorems.hex_2a.hex_c8.Thm_RH1E6S04_group_013
import Theorems.hex_eb.hex_fb.Thm_RH1E6S04_group_014
import Theorems.hex_8b.hex_71.Thm_RH1E6S04_group_015
import Theorems.hex_a3.hex_0b.Thm_RH1E6S04_group_016
import Theorems.hex_b3.hex_e0.Thm_RH1E6S04_group_017
import Theorems.hex_77.hex_f4.Thm_RH1E6S04_group_018
import Theorems.hex_5c.hex_db.Thm_RH1E6S04_group_019
import Theorems.hex_e4.hex_67.Thm_RH1E6S04_group_020
import Theorems.hex_ed.hex_7c.Thm_RH1E6S04_group_021
import Theorems.hex_99.hex_60.Thm_RH1E6S04_group_022
import Theorems.hex_f2.hex_92.Thm_RH1E6S04_group_023
import Theorems.hex_97.hex_64.Thm_RH1E6S04_group_024
import Theorems.hex_27.hex_05.Thm_RH1E6S04_group_025
import Theorems.hex_87.hex_7a.Thm_RH1E6S04_group_026
import Theorems.hex_15.hex_bb.Thm_RH1E6S04_group_027
import Theorems.hex_5c.hex_f1.Thm_RH1E6S04_group_028
import Theorems.hex_68.hex_88.Thm_RH1E6S04_group_029
import Theorems.hex_95.hex_51.Thm_RH1E6S04_group_030
import Theorems.hex_b7.hex_95.Thm_RH1E6S04_group_031
import Theorems.hex_70.hex_ba.Thm_RH1E6S04_group_032
import Theorems.hex_55.hex_d0.Thm_RH1E6S04_group_033
import Theorems.hex_f1.hex_68.Thm_RH1E6S04_group_034
import Theorems.hex_7c.hex_6f.Thm_RH1E6S04_group_035
import Theorems.hex_c7.hex_60.Thm_RH1E6S04_group_036
import Theorems.hex_d3.hex_ed.Thm_RH1E6S04_group_037
import Theorems.hex_11.hex_65.Thm_RH1E6S04_group_038
import Theorems.hex_4b.hex_7e.Thm_RH1E6S04_group_039
import Theorems.hex_1b.hex_26.Thm_RH1E6S04_group_040
import Theorems.hex_d1.hex_40.Thm_RH1E6S04_group_041
import Theorems.hex_76.hex_b1.Thm_RH1E6S04_group_042
import Theorems.hex_a5.hex_13.Thm_RH1E6S04_group_043
import Theorems.hex_f2.hex_eb.Thm_RH1E6S04_group_044
import Theorems.hex_0f.hex_b0.Thm_RH1E6S04_group_045
import Theorems.hex_6c.hex_5a.Thm_RH1E6S04_group_046
import Theorems.hex_67.hex_35.Thm_RH1E6S04_group_047
import Theorems.hex_02.hex_1f.Thm_RH1E6S04_group_048
import Theorems.hex_d6.hex_05.Thm_RH1E6S04_group_049
import Theorems.hex_55.hex_75.Thm_RH1E6S04_group_050
import Theorems.hex_ee.hex_47.Thm_RH1E6S04_group_051
import Theorems.hex_89.hex_60.Thm_RH1E6S04_group_052
import Theorems.hex_c2.hex_f0.Thm_RH1E6S04_group_053
import Theorems.hex_01.hex_3e.Thm_RH1E6S04_group_054
import Theorems.hex_0e.hex_66.Thm_RH1E6S04_group_055
import Theorems.hex_30.hex_22.Thm_RH1E6S04_group_056
import Theorems.hex_02.hex_cf.Thm_RH1E6S04_group_057
import Theorems.hex_9f.hex_45.Thm_RH1E6S04_group_058
import Theorems.hex_d8.hex_7b.Thm_RH1E6S04_group_059
import Theorems.hex_a1.hex_a0.Thm_RH1E6S04_group_060
import Theorems.hex_61.hex_35.Thm_RH1E6S04_group_061
import Theorems.hex_72.hex_1b.Thm_RH1E6S04_group_062
import Theorems.hex_5b.hex_0d.Thm_RH1E6S04_group_063
import Theorems.hex_ae.hex_23.Thm_RH1E6S04_group_064
import Theorems.hex_0d.hex_62.Thm_RH1E6S04_group_065
import Theorems.hex_8a.hex_64.Thm_RH1E6S04_group_066
import Theorems.hex_fe.hex_95.Thm_RH1E6S04_group_067
import Theorems.hex_4c.hex_47.Thm_RH1E6S04_group_068
import Theorems.hex_d2.hex_5d.Thm_RH1E6S04_group_069
import Theorems.hex_18.hex_d4.Thm_RH1E6S04_group_070
import Theorems.hex_19.hex_6c.Thm_RH1E6S04_group_071
import Theorems.hex_80.hex_9d.Thm_RH1E6S04_group_072
import Theorems.hex_8f.hex_55.Thm_RH1E6S04_group_073
import Theorems.hex_b0.hex_5a.Thm_RH1E6S04_group_074
import Theorems.hex_1b.hex_34.Thm_RH1E6S04_group_075
import Theorems.hex_44.hex_51.Thm_RH1E6S04_group_076
import Theorems.hex_3d.hex_2d.Thm_RH1E6S04_group_077
import Theorems.hex_66.hex_14.Thm_RH1E6S04_group_078
import Theorems.hex_27.hex_f2.Thm_RH1E6S04_group_079
import Theorems.hex_03.hex_84.Thm_RH1E6S04_group_080
import Theorems.hex_f6.hex_85.Thm_RH1E6S04_group_081
import Theorems.hex_6a.hex_0e.Thm_RH1E6S04_group_082
import Theorems.hex_7a.hex_d7.Thm_RH1E6S04_group_083
import Theorems.hex_ad.hex_1e.Thm_RH1E6S04_group_084
import Theorems.hex_99.hex_59.Thm_RH1E6S04_part_085_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((19660800000 : ℝ) / 65536) ((22937600000 : ℝ) / 65536) 86363 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_000 RH1E6S04.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_003 RH1E6S04.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_005 RH1E6S04.group_006) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_007 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_008 RH1E6S04.group_009)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_010 RH1E6S04.group_011) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_012 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_013 RH1E6S04.group_014))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_015 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_016 RH1E6S04.group_017)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_018 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_019 RH1E6S04.group_020))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_021 RH1E6S04.group_022) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_023 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_024 RH1E6S04.group_025))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_026 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_027 RH1E6S04.group_028)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_029 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_030 RH1E6S04.group_031)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_032 RH1E6S04.group_033) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_034 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_035 RH1E6S04.group_036))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_037 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_038 RH1E6S04.group_039)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_040 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_041 RH1E6S04.group_042)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_043 RH1E6S04.group_044) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_045 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_046 RH1E6S04.group_047))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_048 RH1E6S04.group_049) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_050 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_051 RH1E6S04.group_052)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_053 RH1E6S04.group_054) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_055 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_056 RH1E6S04.group_057))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_058 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_059 RH1E6S04.group_060)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_061 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_062 RH1E6S04.group_063))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_064 RH1E6S04.group_065) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_066 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_067 RH1E6S04.group_068))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_069 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_070 RH1E6S04.group_071)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_072 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_073 RH1E6S04.group_074)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_075 RH1E6S04.group_076) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_077 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_078 RH1E6S04.group_079))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_080 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_081 RH1E6S04.group_082)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_083 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S04.group_084 RH1E6S04.part_085_0)))))))
