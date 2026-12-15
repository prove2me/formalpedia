-- Prove2me | solution 2 for RH1E6S00.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:24.211192+00:00
-- url     : https://prove2.me/submissions/ac9c66a4-f4c3-4632-85cf-6cf420b7fdf9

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
import Theorems.hex_ca.hex_51.Thm_RH1E6S00_group_000
import Theorems.hex_5a.hex_6e.Thm_RH1E6S00_group_001
import Theorems.hex_18.hex_b3.Thm_RH1E6S00_group_002
import Theorems.hex_44.hex_19.Thm_RH1E6S00_group_003
import Theorems.hex_7c.hex_e5.Thm_RH1E6S00_group_004
import Theorems.hex_1e.hex_80.Thm_RH1E6S00_group_005
import Theorems.hex_5e.hex_ca.Thm_RH1E6S00_group_006
import Theorems.hex_0f.hex_1b.Thm_RH1E6S00_group_007
import Theorems.hex_9e.hex_d4.Thm_RH1E6S00_group_008
import Theorems.hex_7d.hex_f9.Thm_RH1E6S00_group_009
import Theorems.hex_58.hex_77.Thm_RH1E6S00_group_010
import Theorems.hex_03.hex_6d.Thm_RH1E6S00_group_011
import Theorems.hex_da.hex_7c.Thm_RH1E6S00_group_012
import Theorems.hex_8f.hex_90.Thm_RH1E6S00_group_013
import Theorems.hex_c4.hex_d6.Thm_RH1E6S00_group_014
import Theorems.hex_36.hex_04.Thm_RH1E6S00_group_015
import Theorems.hex_c1.hex_48.Thm_RH1E6S00_group_016
import Theorems.hex_aa.hex_1b.Thm_RH1E6S00_group_017
import Theorems.hex_76.hex_ce.Thm_RH1E6S00_group_018
import Theorems.hex_b1.hex_39.Thm_RH1E6S00_group_019
import Theorems.hex_1b.hex_4b.Thm_RH1E6S00_group_020
import Theorems.hex_ed.hex_4a.Thm_RH1E6S00_group_021
import Theorems.hex_07.hex_e1.Thm_RH1E6S00_group_022
import Theorems.hex_20.hex_39.Thm_RH1E6S00_group_023
import Theorems.hex_40.hex_b4.Thm_RH1E6S00_group_024
import Theorems.hex_c1.hex_22.Thm_RH1E6S00_group_025
import Theorems.hex_e2.hex_9e.Thm_RH1E6S00_group_026
import Theorems.hex_53.hex_51.Thm_RH1E6S00_group_027
import Theorems.hex_23.hex_9b.Thm_RH1E6S00_group_028
import Theorems.hex_29.hex_73.Thm_RH1E6S00_group_029
import Theorems.hex_09.hex_db.Thm_RH1E6S00_group_030
import Theorems.hex_e6.hex_5a.Thm_RH1E6S00_group_031
import Theorems.hex_32.hex_76.Thm_RH1E6S00_group_032
import Theorems.hex_f6.hex_05.Thm_RH1E6S00_group_033
import Theorems.hex_e5.hex_a1.Thm_RH1E6S00_group_034
import Theorems.hex_cd.hex_b9.Thm_RH1E6S00_group_035
import Theorems.hex_17.hex_61.Thm_RH1E6S00_group_036
import Theorems.hex_ad.hex_d2.Thm_RH1E6S00_group_037
import Theorems.hex_ab.hex_2c.Thm_RH1E6S00_group_038
import Theorems.hex_cd.hex_07.Thm_RH1E6S00_group_039
import Theorems.hex_71.hex_24.Thm_RH1E6S00_group_040
import Theorems.hex_7f.hex_d7.Thm_RH1E6S00_group_041
import Theorems.hex_17.hex_11.Thm_RH1E6S00_group_042
import Theorems.hex_7e.hex_a0.Thm_RH1E6S00_group_043
import Theorems.hex_79.hex_96.Thm_RH1E6S00_group_044
import Theorems.hex_2a.hex_33.Thm_RH1E6S00_group_045
import Theorems.hex_8b.hex_95.Thm_RH1E6S00_group_046
import Theorems.hex_ca.hex_8e.Thm_RH1E6S00_group_047
import Theorems.hex_62.hex_ee.Thm_RH1E6S00_group_048
import Theorems.hex_b7.hex_73.Thm_RH1E6S00_group_049
import Theorems.hex_f9.hex_42.Thm_RH1E6S00_group_050
import Theorems.hex_98.hex_03.Thm_RH1E6S00_group_051
import Theorems.hex_83.hex_c1.Thm_RH1E6S00_group_052
import Theorems.hex_0e.hex_32.Thm_RH1E6S00_group_053
import Theorems.hex_d7.hex_18.Thm_RH1E6S00_group_054
import Theorems.hex_f2.hex_47.Thm_RH1E6S00_group_055
import Theorems.hex_c8.hex_ec.Thm_RH1E6S00_group_056
import Theorems.hex_3c.hex_f7.Thm_RH1E6S00_group_057
import Theorems.hex_23.hex_92.Thm_RH1E6S00_group_058
import Theorems.hex_fb.hex_c8.Thm_RH1E6S00_group_059
import Theorems.hex_4b.hex_e6.Thm_RH1E6S00_group_060
import Theorems.hex_61.hex_51.Thm_RH1E6S00_group_061
import Theorems.hex_22.hex_a3.Thm_RH1E6S00_group_062
import Theorems.hex_17.hex_73.Thm_RH1E6S00_group_063
import Theorems.hex_bb.hex_19.Thm_RH1E6S00_group_064
import Theorems.hex_ca.hex_bd.Thm_RH1E6S00_group_065
import Theorems.hex_ff.hex_ad.Thm_RH1E6S00_group_066
import Theorems.hex_ac.hex_99.Thm_RH1E6S00_group_067
import Theorems.hex_1d.hex_a2.Thm_RH1E6S00_group_068
import Theorems.hex_6f.hex_e1.Thm_RH1E6S00_group_069
import Theorems.hex_f0.hex_9a.Thm_RH1E6S00_group_070
import Theorems.hex_4c.hex_32.Thm_RH1E6S00_group_071
import Theorems.hex_3b.hex_32.Thm_RH1E6S00_group_072
import Theorems.hex_a1.hex_2a.Thm_RH1E6S00_group_073
import Theorems.hex_95.hex_78.Thm_RH1E6S00_group_074
import Theorems.hex_9a.hex_5e.Thm_RH1E6S00_group_075
import Theorems.hex_9a.hex_e5.Thm_RH1E6S00_group_076
import Theorems.hex_58.hex_af.Thm_RH1E6S00_group_077

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((6553600000 : ℝ) / 65536) ((9830400000 : ℝ) / 65536) 78713 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_000 RH1E6S00.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_002 RH1E6S00.group_003)) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_004 RH1E6S00.group_005) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_006 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_007 RH1E6S00.group_008)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_009 RH1E6S00.group_010) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_011 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_012 RH1E6S00.group_013))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_014 RH1E6S00.group_015) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_016 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_017 RH1E6S00.group_018))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_019 RH1E6S00.group_020) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_021 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_022 RH1E6S00.group_023))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_024 RH1E6S00.group_025) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_026 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_027 RH1E6S00.group_028)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_029 RH1E6S00.group_030) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_031 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_032 RH1E6S00.group_033))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_034 RH1E6S00.group_035) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_036 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_037 RH1E6S00.group_038)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_039 RH1E6S00.group_040) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_041 RH1E6S00.group_042)) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_043 RH1E6S00.group_044) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_045 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_046 RH1E6S00.group_047)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_048 RH1E6S00.group_049) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_050 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_051 RH1E6S00.group_052))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_053 RH1E6S00.group_054) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_055 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_056 RH1E6S00.group_057))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_058 RH1E6S00.group_059) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_060 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_061 RH1E6S00.group_062))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_063 RH1E6S00.group_064) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_065 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_066 RH1E6S00.group_067)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_068 RH1E6S00.group_069) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_070 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_071 RH1E6S00.group_072))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_073 RH1E6S00.group_074) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_075 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S00.group_076 RH1E6S00.group_077)))))))
