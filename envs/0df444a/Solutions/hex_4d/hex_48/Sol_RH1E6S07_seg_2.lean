-- Prove2me | solution 2 for RH1E6S07.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.489833+00:00
-- url     : https://prove2.me/submissions/d42a9f8e-9a04-42fa-8c42-58f5dde5742a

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
import Theorems.hex_ff.hex_f0.Thm_RH1E6S07_group_000
import Theorems.hex_c0.hex_53.Thm_RH1E6S07_group_001
import Theorems.hex_c0.hex_a2.Thm_RH1E6S07_group_002
import Theorems.hex_c3.hex_96.Thm_RH1E6S07_group_003
import Theorems.hex_dd.hex_31.Thm_RH1E6S07_group_004
import Theorems.hex_19.hex_3b.Thm_RH1E6S07_group_005
import Theorems.hex_0c.hex_5f.Thm_RH1E6S07_group_006
import Theorems.hex_b1.hex_4e.Thm_RH1E6S07_group_007
import Theorems.hex_14.hex_76.Thm_RH1E6S07_group_008
import Theorems.hex_89.hex_2b.Thm_RH1E6S07_group_009
import Theorems.hex_bd.hex_89.Thm_RH1E6S07_group_010
import Theorems.hex_21.hex_fc.Thm_RH1E6S07_group_011
import Theorems.hex_21.hex_8d.Thm_RH1E6S07_group_012
import Theorems.hex_54.hex_bc.Thm_RH1E6S07_group_013
import Theorems.hex_c8.hex_11.Thm_RH1E6S07_group_014
import Theorems.hex_3a.hex_28.Thm_RH1E6S07_group_015
import Theorems.hex_0c.hex_ae.Thm_RH1E6S07_group_016
import Theorems.hex_56.hex_ac.Thm_RH1E6S07_group_017
import Theorems.hex_5d.hex_61.Thm_RH1E6S07_group_018
import Theorems.hex_a7.hex_09.Thm_RH1E6S07_group_019
import Theorems.hex_40.hex_dc.Thm_RH1E6S07_group_020
import Theorems.hex_b6.hex_eb.Thm_RH1E6S07_group_021
import Theorems.hex_a3.hex_17.Thm_RH1E6S07_group_022
import Theorems.hex_48.hex_2e.Thm_RH1E6S07_group_023
import Theorems.hex_50.hex_7d.Thm_RH1E6S07_group_024
import Theorems.hex_74.hex_47.Thm_RH1E6S07_group_025
import Theorems.hex_69.hex_f2.Thm_RH1E6S07_group_026
import Theorems.hex_40.hex_33.Thm_RH1E6S07_group_027
import Theorems.hex_fd.hex_8e.Thm_RH1E6S07_group_028
import Theorems.hex_ec.hex_ba.Thm_RH1E6S07_group_029
import Theorems.hex_ff.hex_51.Thm_RH1E6S07_group_030
import Theorems.hex_57.hex_8a.Thm_RH1E6S07_group_031
import Theorems.hex_59.hex_21.Thm_RH1E6S07_group_032
import Theorems.hex_a5.hex_a2.Thm_RH1E6S07_group_033
import Theorems.hex_0e.hex_d7.Thm_RH1E6S07_group_034
import Theorems.hex_61.hex_21.Thm_RH1E6S07_group_035
import Theorems.hex_09.hex_a2.Thm_RH1E6S07_group_036
import Theorems.hex_f2.hex_4b.Thm_RH1E6S07_group_037
import Theorems.hex_b7.hex_27.Thm_RH1E6S07_group_038
import Theorems.hex_6b.hex_96.Thm_RH1E6S07_group_039
import Theorems.hex_95.hex_d9.Thm_RH1E6S07_group_040
import Theorems.hex_a0.hex_a5.Thm_RH1E6S07_group_041
import Theorems.hex_e2.hex_e7.Thm_RH1E6S07_group_042
import Theorems.hex_de.hex_24.Thm_RH1E6S07_group_043
import Theorems.hex_ce.hex_66.Thm_RH1E6S07_group_044
import Theorems.hex_28.hex_f4.Thm_RH1E6S07_group_045
import Theorems.hex_4e.hex_96.Thm_RH1E6S07_group_046
import Theorems.hex_ed.hex_61.Thm_RH1E6S07_group_047
import Theorems.hex_c0.hex_37.Thm_RH1E6S07_group_048
import Theorems.hex_41.hex_ed.Thm_RH1E6S07_group_049
import Theorems.hex_2b.hex_08.Thm_RH1E6S07_group_050
import Theorems.hex_10.hex_b9.Thm_RH1E6S07_group_051
import Theorems.hex_3d.hex_2b.Thm_RH1E6S07_group_052
import Theorems.hex_cf.hex_02.Thm_RH1E6S07_group_053
import Theorems.hex_2d.hex_7d.Thm_RH1E6S07_group_054
import Theorems.hex_69.hex_99.Thm_RH1E6S07_group_055
import Theorems.hex_91.hex_99.Thm_RH1E6S07_group_056
import Theorems.hex_17.hex_91.Thm_RH1E6S07_group_057
import Theorems.hex_74.hex_e2.Thm_RH1E6S07_group_058
import Theorems.hex_51.hex_ba.Thm_RH1E6S07_group_059
import Theorems.hex_9d.hex_d5.Thm_RH1E6S07_group_060
import Theorems.hex_be.hex_dd.Thm_RH1E6S07_group_061
import Theorems.hex_6f.hex_a8.Thm_RH1E6S07_group_062
import Theorems.hex_c6.hex_e6.Thm_RH1E6S07_group_063
import Theorems.hex_e4.hex_89.Thm_RH1E6S07_group_064
import Theorems.hex_17.hex_b4.Thm_RH1E6S07_group_065
import Theorems.hex_04.hex_f4.Thm_RH1E6S07_group_066
import Theorems.hex_57.hex_46.Thm_RH1E6S07_group_067
import Theorems.hex_db.hex_5f.Thm_RH1E6S07_group_068
import Theorems.hex_19.hex_e3.Thm_RH1E6S07_group_069
import Theorems.hex_c4.hex_64.Thm_RH1E6S07_group_070
import Theorems.hex_1e.hex_2f.Thm_RH1E6S07_group_071
import Theorems.hex_40.hex_fc.Thm_RH1E6S07_group_072
import Theorems.hex_5d.hex_fe.Thm_RH1E6S07_group_073
import Theorems.hex_d1.hex_90.Thm_RH1E6S07_group_074
import Theorems.hex_1c.hex_86.Thm_RH1E6S07_group_075
import Theorems.hex_c2.hex_ea.Thm_RH1E6S07_group_076
import Theorems.hex_ce.hex_35.Thm_RH1E6S07_group_077
import Theorems.hex_a3.hex_ce.Thm_RH1E6S07_group_078
import Theorems.hex_87.hex_b8.Thm_RH1E6S07_group_079
import Theorems.hex_6a.hex_ea.Thm_RH1E6S07_group_080
import Theorems.hex_ea.hex_e5.Thm_RH1E6S07_group_081
import Theorems.hex_32.hex_c8.Thm_RH1E6S07_group_082
import Theorems.hex_d7.hex_57.Thm_RH1E6S07_group_083
import Theorems.hex_57.hex_83.Thm_RH1E6S07_group_084
import Theorems.hex_6b.hex_4e.Thm_RH1E6S07_group_085
import Theorems.hex_00.hex_56.Thm_RH1E6S07_group_086
import Theorems.hex_5b.hex_d4.Thm_RH1E6S07_group_087

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((29491200000 : ℝ) / 65536) ((32768000000 : ℝ) / 65536) 89388 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_000 RH1E6S07.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_003 RH1E6S07.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_005 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_006 RH1E6S07.group_007)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_008 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_009 RH1E6S07.group_010)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_011 RH1E6S07.group_012) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_013 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_014 RH1E6S07.group_015))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_016 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_017 RH1E6S07.group_018)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_019 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_020 RH1E6S07.group_021))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_022 RH1E6S07.group_023) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_024 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_025 RH1E6S07.group_026))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_027 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_028 RH1E6S07.group_029)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_030 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_031 RH1E6S07.group_032)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_033 RH1E6S07.group_034) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_035 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_036 RH1E6S07.group_037))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_038 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_039 RH1E6S07.group_040)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_041 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_042 RH1E6S07.group_043)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_044 RH1E6S07.group_045) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_046 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_047 RH1E6S07.group_048))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_049 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_050 RH1E6S07.group_051)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_052 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_053 RH1E6S07.group_054)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_055 RH1E6S07.group_056) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_057 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_058 RH1E6S07.group_059))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_060 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_061 RH1E6S07.group_062)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_063 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_064 RH1E6S07.group_065))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_066 RH1E6S07.group_067) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_068 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_069 RH1E6S07.group_070))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_071 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_072 RH1E6S07.group_073)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_074 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_075 RH1E6S07.group_076)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_077 RH1E6S07.group_078) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_079 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_080 RH1E6S07.group_081))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_082 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_083 RH1E6S07.group_084)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_085 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S07.group_086 RH1E6S07.group_087)))))))
