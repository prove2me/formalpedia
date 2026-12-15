-- Prove2me | solution 2 for RH1E6S06.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.539703+00:00
-- url     : https://prove2.me/submissions/cd1acbdc-28f9-49f2-addf-48c795fef40e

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
import Theorems.hex_5f.hex_2a.Thm_RH1E6S06_group_000
import Theorems.hex_0c.hex_ed.Thm_RH1E6S06_group_001
import Theorems.hex_5e.hex_0f.Thm_RH1E6S06_group_002
import Theorems.hex_6c.hex_b9.Thm_RH1E6S06_group_003
import Theorems.hex_50.hex_f8.Thm_RH1E6S06_group_004
import Theorems.hex_38.hex_67.Thm_RH1E6S06_group_005
import Theorems.hex_59.hex_76.Thm_RH1E6S06_group_006
import Theorems.hex_14.hex_cc.Thm_RH1E6S06_group_007
import Theorems.hex_d7.hex_52.Thm_RH1E6S06_group_008
import Theorems.hex_72.hex_f5.Thm_RH1E6S06_group_009
import Theorems.hex_b0.hex_db.Thm_RH1E6S06_group_010
import Theorems.hex_0c.hex_0b.Thm_RH1E6S06_group_011
import Theorems.hex_b6.hex_2b.Thm_RH1E6S06_group_012
import Theorems.hex_34.hex_11.Thm_RH1E6S06_group_013
import Theorems.hex_44.hex_f6.Thm_RH1E6S06_group_014
import Theorems.hex_d5.hex_06.Thm_RH1E6S06_group_015
import Theorems.hex_96.hex_9e.Thm_RH1E6S06_group_016
import Theorems.hex_b0.hex_77.Thm_RH1E6S06_group_017
import Theorems.hex_05.hex_6e.Thm_RH1E6S06_group_018
import Theorems.hex_5d.hex_5b.Thm_RH1E6S06_group_019
import Theorems.hex_04.hex_57.Thm_RH1E6S06_group_020
import Theorems.hex_05.hex_c1.Thm_RH1E6S06_group_021
import Theorems.hex_1f.hex_94.Thm_RH1E6S06_group_022
import Theorems.hex_75.hex_f2.Thm_RH1E6S06_group_023
import Theorems.hex_ae.hex_4b.Thm_RH1E6S06_group_024
import Theorems.hex_26.hex_bf.Thm_RH1E6S06_group_025
import Theorems.hex_bc.hex_b3.Thm_RH1E6S06_group_026
import Theorems.hex_8e.hex_85.Thm_RH1E6S06_group_027
import Theorems.hex_32.hex_77.Thm_RH1E6S06_group_028
import Theorems.hex_b2.hex_f7.Thm_RH1E6S06_group_029
import Theorems.hex_71.hex_91.Thm_RH1E6S06_group_030
import Theorems.hex_4c.hex_7a.Thm_RH1E6S06_group_031
import Theorems.hex_8c.hex_2e.Thm_RH1E6S06_group_032
import Theorems.hex_86.hex_3e.Thm_RH1E6S06_group_033
import Theorems.hex_5d.hex_30.Thm_RH1E6S06_group_034
import Theorems.hex_4d.hex_14.Thm_RH1E6S06_group_035
import Theorems.hex_d6.hex_96.Thm_RH1E6S06_group_036
import Theorems.hex_e6.hex_80.Thm_RH1E6S06_group_037
import Theorems.hex_e3.hex_cf.Thm_RH1E6S06_group_038
import Theorems.hex_1a.hex_66.Thm_RH1E6S06_group_039
import Theorems.hex_3c.hex_87.Thm_RH1E6S06_group_040
import Theorems.hex_27.hex_73.Thm_RH1E6S06_group_041
import Theorems.hex_9a.hex_35.Thm_RH1E6S06_group_042
import Theorems.hex_87.hex_2e.Thm_RH1E6S06_group_043
import Theorems.hex_aa.hex_66.Thm_RH1E6S06_group_044
import Theorems.hex_c7.hex_50.Thm_RH1E6S06_group_045
import Theorems.hex_1d.hex_72.Thm_RH1E6S06_group_046
import Theorems.hex_52.hex_94.Thm_RH1E6S06_group_047
import Theorems.hex_93.hex_69.Thm_RH1E6S06_group_048
import Theorems.hex_33.hex_42.Thm_RH1E6S06_group_049
import Theorems.hex_cc.hex_ed.Thm_RH1E6S06_group_050
import Theorems.hex_86.hex_ea.Thm_RH1E6S06_group_051
import Theorems.hex_71.hex_82.Thm_RH1E6S06_group_052
import Theorems.hex_fd.hex_23.Thm_RH1E6S06_group_053
import Theorems.hex_97.hex_e5.Thm_RH1E6S06_group_054
import Theorems.hex_3a.hex_f0.Thm_RH1E6S06_group_055
import Theorems.hex_e0.hex_b7.Thm_RH1E6S06_group_056
import Theorems.hex_35.hex_62.Thm_RH1E6S06_group_057
import Theorems.hex_6e.hex_85.Thm_RH1E6S06_group_058
import Theorems.hex_44.hex_1d.Thm_RH1E6S06_group_059
import Theorems.hex_81.hex_d6.Thm_RH1E6S06_group_060
import Theorems.hex_e7.hex_39.Thm_RH1E6S06_group_061
import Theorems.hex_5a.hex_4b.Thm_RH1E6S06_group_062
import Theorems.hex_18.hex_a4.Thm_RH1E6S06_group_063
import Theorems.hex_3e.hex_67.Thm_RH1E6S06_group_064
import Theorems.hex_4f.hex_9c.Thm_RH1E6S06_group_065
import Theorems.hex_89.hex_bd.Thm_RH1E6S06_group_066
import Theorems.hex_86.hex_d5.Thm_RH1E6S06_group_067
import Theorems.hex_62.hex_be.Thm_RH1E6S06_group_068
import Theorems.hex_a9.hex_0d.Thm_RH1E6S06_group_069
import Theorems.hex_a1.hex_71.Thm_RH1E6S06_group_070
import Theorems.hex_40.hex_c8.Thm_RH1E6S06_group_071
import Theorems.hex_a2.hex_54.Thm_RH1E6S06_group_072
import Theorems.hex_d5.hex_1c.Thm_RH1E6S06_group_073
import Theorems.hex_68.hex_a1.Thm_RH1E6S06_group_074
import Theorems.hex_ed.hex_f1.Thm_RH1E6S06_group_075
import Theorems.hex_04.hex_e5.Thm_RH1E6S06_group_076
import Theorems.hex_4c.hex_06.Thm_RH1E6S06_group_077
import Theorems.hex_eb.hex_b0.Thm_RH1E6S06_group_078
import Theorems.hex_18.hex_28.Thm_RH1E6S06_group_079
import Theorems.hex_d2.hex_c0.Thm_RH1E6S06_group_080
import Theorems.hex_cb.hex_68.Thm_RH1E6S06_group_081
import Theorems.hex_2f.hex_f1.Thm_RH1E6S06_group_082
import Theorems.hex_99.hex_a4.Thm_RH1E6S06_group_083
import Theorems.hex_67.hex_80.Thm_RH1E6S06_group_084
import Theorems.hex_35.hex_19.Thm_RH1E6S06_group_085
import Theorems.hex_d0.hex_0a.Thm_RH1E6S06_group_086
import Theorems.hex_ef.hex_a1.Thm_RH1E6S06_group_087

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((26214400000 : ℝ) / 65536) ((29491200000 : ℝ) / 65536) 88501 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_000 RH1E6S06.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_003 RH1E6S06.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_005 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_006 RH1E6S06.group_007)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_008 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_009 RH1E6S06.group_010)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_011 RH1E6S06.group_012) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_013 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_014 RH1E6S06.group_015))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_016 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_017 RH1E6S06.group_018)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_019 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_020 RH1E6S06.group_021))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_022 RH1E6S06.group_023) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_024 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_025 RH1E6S06.group_026))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_027 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_028 RH1E6S06.group_029)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_030 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_031 RH1E6S06.group_032)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_033 RH1E6S06.group_034) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_035 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_036 RH1E6S06.group_037))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_038 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_039 RH1E6S06.group_040)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_041 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_042 RH1E6S06.group_043)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_044 RH1E6S06.group_045) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_046 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_047 RH1E6S06.group_048))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_049 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_050 RH1E6S06.group_051)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_052 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_053 RH1E6S06.group_054)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_055 RH1E6S06.group_056) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_057 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_058 RH1E6S06.group_059))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_060 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_061 RH1E6S06.group_062)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_063 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_064 RH1E6S06.group_065))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_066 RH1E6S06.group_067) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_068 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_069 RH1E6S06.group_070))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_071 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_072 RH1E6S06.group_073)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_074 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_075 RH1E6S06.group_076)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_077 RH1E6S06.group_078) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_079 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_080 RH1E6S06.group_081))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_082 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_083 RH1E6S06.group_084)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_085 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S06.group_086 RH1E6S06.group_087)))))))
