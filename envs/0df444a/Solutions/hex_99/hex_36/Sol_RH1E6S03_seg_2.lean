-- Prove2me | solution 2 for RH1E6S03.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.663854+00:00
-- url     : https://prove2.me/submissions/005ea291-ca0e-4ef4-9191-09303fb1915a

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
import Theorems.hex_6e.hex_9a.Thm_RH1E6S03_group_000
import Theorems.hex_85.hex_66.Thm_RH1E6S03_group_001
import Theorems.hex_3d.hex_3a.Thm_RH1E6S03_group_002
import Theorems.hex_fc.hex_7f.Thm_RH1E6S03_group_003
import Theorems.hex_00.hex_90.Thm_RH1E6S03_group_004
import Theorems.hex_48.hex_d5.Thm_RH1E6S03_group_005
import Theorems.hex_b3.hex_4d.Thm_RH1E6S03_group_006
import Theorems.hex_39.hex_62.Thm_RH1E6S03_group_007
import Theorems.hex_f6.hex_eb.Thm_RH1E6S03_group_008
import Theorems.hex_52.hex_75.Thm_RH1E6S03_group_009
import Theorems.hex_92.hex_ab.Thm_RH1E6S03_group_010
import Theorems.hex_5b.hex_63.Thm_RH1E6S03_group_011
import Theorems.hex_58.hex_28.Thm_RH1E6S03_group_012
import Theorems.hex_88.hex_ef.Thm_RH1E6S03_group_013
import Theorems.hex_2b.hex_97.Thm_RH1E6S03_group_014
import Theorems.hex_8a.hex_ed.Thm_RH1E6S03_group_015
import Theorems.hex_15.hex_5a.Thm_RH1E6S03_group_016
import Theorems.hex_d6.hex_54.Thm_RH1E6S03_group_017
import Theorems.hex_14.hex_ce.Thm_RH1E6S03_group_018
import Theorems.hex_ba.hex_f5.Thm_RH1E6S03_group_019
import Theorems.hex_ec.hex_d9.Thm_RH1E6S03_group_020
import Theorems.hex_34.hex_3e.Thm_RH1E6S03_group_021
import Theorems.hex_2c.hex_72.Thm_RH1E6S03_group_022
import Theorems.hex_d8.hex_30.Thm_RH1E6S03_group_023
import Theorems.hex_6a.hex_bc.Thm_RH1E6S03_group_024
import Theorems.hex_09.hex_0d.Thm_RH1E6S03_group_025
import Theorems.hex_50.hex_ee.Thm_RH1E6S03_group_026
import Theorems.hex_86.hex_17.Thm_RH1E6S03_group_027
import Theorems.hex_4e.hex_5e.Thm_RH1E6S03_group_028
import Theorems.hex_60.hex_ce.Thm_RH1E6S03_group_029
import Theorems.hex_07.hex_36.Thm_RH1E6S03_group_030
import Theorems.hex_0a.hex_69.Thm_RH1E6S03_group_031
import Theorems.hex_bd.hex_b0.Thm_RH1E6S03_group_032
import Theorems.hex_9f.hex_c1.Thm_RH1E6S03_group_033
import Theorems.hex_a5.hex_1d.Thm_RH1E6S03_group_034
import Theorems.hex_3d.hex_07.Thm_RH1E6S03_group_035
import Theorems.hex_aa.hex_be.Thm_RH1E6S03_group_036
import Theorems.hex_4b.hex_e1.Thm_RH1E6S03_group_037
import Theorems.hex_45.hex_bf.Thm_RH1E6S03_group_038
import Theorems.hex_28.hex_bd.Thm_RH1E6S03_group_039
import Theorems.hex_3e.hex_48.Thm_RH1E6S03_group_040
import Theorems.hex_42.hex_5b.Thm_RH1E6S03_group_041
import Theorems.hex_e4.hex_46.Thm_RH1E6S03_group_042
import Theorems.hex_f0.hex_0d.Thm_RH1E6S03_group_043
import Theorems.hex_bf.hex_fd.Thm_RH1E6S03_group_044
import Theorems.hex_cf.hex_11.Thm_RH1E6S03_group_045
import Theorems.hex_19.hex_b4.Thm_RH1E6S03_group_046
import Theorems.hex_9b.hex_0d.Thm_RH1E6S03_group_047
import Theorems.hex_57.hex_66.Thm_RH1E6S03_group_048
import Theorems.hex_e1.hex_84.Thm_RH1E6S03_group_049
import Theorems.hex_bd.hex_95.Thm_RH1E6S03_group_050
import Theorems.hex_69.hex_56.Thm_RH1E6S03_group_051
import Theorems.hex_4d.hex_fc.Thm_RH1E6S03_group_052
import Theorems.hex_c0.hex_b2.Thm_RH1E6S03_group_053
import Theorems.hex_e8.hex_94.Thm_RH1E6S03_group_054
import Theorems.hex_ab.hex_4c.Thm_RH1E6S03_group_055
import Theorems.hex_e6.hex_55.Thm_RH1E6S03_group_056
import Theorems.hex_29.hex_4e.Thm_RH1E6S03_group_057
import Theorems.hex_c3.hex_95.Thm_RH1E6S03_group_058
import Theorems.hex_14.hex_47.Thm_RH1E6S03_group_059
import Theorems.hex_5d.hex_85.Thm_RH1E6S03_group_060
import Theorems.hex_4e.hex_4c.Thm_RH1E6S03_group_061
import Theorems.hex_78.hex_99.Thm_RH1E6S03_group_062
import Theorems.hex_0d.hex_c3.Thm_RH1E6S03_group_063
import Theorems.hex_0e.hex_bb.Thm_RH1E6S03_group_064
import Theorems.hex_15.hex_39.Thm_RH1E6S03_group_065
import Theorems.hex_f6.hex_91.Thm_RH1E6S03_group_066
import Theorems.hex_d5.hex_91.Thm_RH1E6S03_group_067
import Theorems.hex_7b.hex_70.Thm_RH1E6S03_group_068
import Theorems.hex_49.hex_e6.Thm_RH1E6S03_group_069
import Theorems.hex_cd.hex_f4.Thm_RH1E6S03_group_070
import Theorems.hex_c4.hex_3d.Thm_RH1E6S03_group_071
import Theorems.hex_97.hex_32.Thm_RH1E6S03_group_072
import Theorems.hex_35.hex_ae.Thm_RH1E6S03_group_073
import Theorems.hex_c2.hex_d4.Thm_RH1E6S03_group_074
import Theorems.hex_a5.hex_af.Thm_RH1E6S03_group_075
import Theorems.hex_1f.hex_f5.Thm_RH1E6S03_group_076
import Theorems.hex_13.hex_43.Thm_RH1E6S03_group_077
import Theorems.hex_20.hex_36.Thm_RH1E6S03_group_078
import Theorems.hex_51.hex_56.Thm_RH1E6S03_group_079
import Theorems.hex_79.hex_ca.Thm_RH1E6S03_group_080
import Theorems.hex_78.hex_95.Thm_RH1E6S03_group_081
import Theorems.hex_0a.hex_14.Thm_RH1E6S03_group_082
import Theorems.hex_7b.hex_ae.Thm_RH1E6S03_group_083

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((16384000000 : ℝ) / 65536) ((19660800000 : ℝ) / 65536) 85031 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_000 RH1E6S03.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_003 RH1E6S03.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_005 RH1E6S03.group_006) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_007 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_008 RH1E6S03.group_009)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_010 RH1E6S03.group_011) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_012 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_013 RH1E6S03.group_014))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_015 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_016 RH1E6S03.group_017)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_018 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_019 RH1E6S03.group_020))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_021 RH1E6S03.group_022) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_023 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_024 RH1E6S03.group_025))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_026 RH1E6S03.group_027) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_028 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_029 RH1E6S03.group_030)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_031 RH1E6S03.group_032) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_033 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_034 RH1E6S03.group_035))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_036 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_037 RH1E6S03.group_038)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_039 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_040 RH1E6S03.group_041)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_042 RH1E6S03.group_043) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_044 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_045 RH1E6S03.group_046))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_047 RH1E6S03.group_048) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_049 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_050 RH1E6S03.group_051)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_052 RH1E6S03.group_053) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_054 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_055 RH1E6S03.group_056))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_057 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_058 RH1E6S03.group_059)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_060 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_061 RH1E6S03.group_062))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_063 RH1E6S03.group_064) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_065 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_066 RH1E6S03.group_067))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_068 RH1E6S03.group_069) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_070 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_071 RH1E6S03.group_072)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_073 RH1E6S03.group_074) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_075 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_076 RH1E6S03.group_077))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_078 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_079 RH1E6S03.group_080)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_081 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S03.group_082 RH1E6S03.group_083)))))))
