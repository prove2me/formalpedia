-- Prove2me | solution 1 for RH1E6S06.seg
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:03:50.182177+00:00
-- url     : https://prove2.me/submissions/4d306433-5c0f-4df4-b6ba-7ecd06cd598c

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
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem RH1E6S06.seg : RS5.BandZeros ((26214400000 : ℝ) / 65536) ((29491200000 : ℝ) / 65536) 88501 := by
  have a0 := RH1E6S06.group_000
  have a1 := RS5.BandZeros.glue (by norm_num) (by norm_num) a0 RH1E6S06.group_001
  have a2 := RS5.BandZeros.glue (by norm_num) (by norm_num) a1 RH1E6S06.group_002
  have a3 := RS5.BandZeros.glue (by norm_num) (by norm_num) a2 RH1E6S06.group_003
  have a4 := RS5.BandZeros.glue (by norm_num) (by norm_num) a3 RH1E6S06.group_004
  have a5 := RS5.BandZeros.glue (by norm_num) (by norm_num) a4 RH1E6S06.group_005
  have a6 := RS5.BandZeros.glue (by norm_num) (by norm_num) a5 RH1E6S06.group_006
  have a7 := RS5.BandZeros.glue (by norm_num) (by norm_num) a6 RH1E6S06.group_007
  have a8 := RS5.BandZeros.glue (by norm_num) (by norm_num) a7 RH1E6S06.group_008
  have a9 := RS5.BandZeros.glue (by norm_num) (by norm_num) a8 RH1E6S06.group_009
  have a10 := RS5.BandZeros.glue (by norm_num) (by norm_num) a9 RH1E6S06.group_010
  have a11 := RS5.BandZeros.glue (by norm_num) (by norm_num) a10 RH1E6S06.group_011
  have a12 := RS5.BandZeros.glue (by norm_num) (by norm_num) a11 RH1E6S06.group_012
  have a13 := RS5.BandZeros.glue (by norm_num) (by norm_num) a12 RH1E6S06.group_013
  have a14 := RS5.BandZeros.glue (by norm_num) (by norm_num) a13 RH1E6S06.group_014
  have a15 := RS5.BandZeros.glue (by norm_num) (by norm_num) a14 RH1E6S06.group_015
  have a16 := RS5.BandZeros.glue (by norm_num) (by norm_num) a15 RH1E6S06.group_016
  have a17 := RS5.BandZeros.glue (by norm_num) (by norm_num) a16 RH1E6S06.group_017
  have a18 := RS5.BandZeros.glue (by norm_num) (by norm_num) a17 RH1E6S06.group_018
  have a19 := RS5.BandZeros.glue (by norm_num) (by norm_num) a18 RH1E6S06.group_019
  have a20 := RS5.BandZeros.glue (by norm_num) (by norm_num) a19 RH1E6S06.group_020
  have a21 := RS5.BandZeros.glue (by norm_num) (by norm_num) a20 RH1E6S06.group_021
  have a22 := RS5.BandZeros.glue (by norm_num) (by norm_num) a21 RH1E6S06.group_022
  have a23 := RS5.BandZeros.glue (by norm_num) (by norm_num) a22 RH1E6S06.group_023
  have a24 := RS5.BandZeros.glue (by norm_num) (by norm_num) a23 RH1E6S06.group_024
  have a25 := RS5.BandZeros.glue (by norm_num) (by norm_num) a24 RH1E6S06.group_025
  have a26 := RS5.BandZeros.glue (by norm_num) (by norm_num) a25 RH1E6S06.group_026
  have a27 := RS5.BandZeros.glue (by norm_num) (by norm_num) a26 RH1E6S06.group_027
  have a28 := RS5.BandZeros.glue (by norm_num) (by norm_num) a27 RH1E6S06.group_028
  have a29 := RS5.BandZeros.glue (by norm_num) (by norm_num) a28 RH1E6S06.group_029
  have a30 := RS5.BandZeros.glue (by norm_num) (by norm_num) a29 RH1E6S06.group_030
  have a31 := RS5.BandZeros.glue (by norm_num) (by norm_num) a30 RH1E6S06.group_031
  have a32 := RS5.BandZeros.glue (by norm_num) (by norm_num) a31 RH1E6S06.group_032
  have a33 := RS5.BandZeros.glue (by norm_num) (by norm_num) a32 RH1E6S06.group_033
  have a34 := RS5.BandZeros.glue (by norm_num) (by norm_num) a33 RH1E6S06.group_034
  have a35 := RS5.BandZeros.glue (by norm_num) (by norm_num) a34 RH1E6S06.group_035
  have a36 := RS5.BandZeros.glue (by norm_num) (by norm_num) a35 RH1E6S06.group_036
  have a37 := RS5.BandZeros.glue (by norm_num) (by norm_num) a36 RH1E6S06.group_037
  have a38 := RS5.BandZeros.glue (by norm_num) (by norm_num) a37 RH1E6S06.group_038
  have a39 := RS5.BandZeros.glue (by norm_num) (by norm_num) a38 RH1E6S06.group_039
  have a40 := RS5.BandZeros.glue (by norm_num) (by norm_num) a39 RH1E6S06.group_040
  have a41 := RS5.BandZeros.glue (by norm_num) (by norm_num) a40 RH1E6S06.group_041
  have a42 := RS5.BandZeros.glue (by norm_num) (by norm_num) a41 RH1E6S06.group_042
  have a43 := RS5.BandZeros.glue (by norm_num) (by norm_num) a42 RH1E6S06.group_043
  have a44 := RS5.BandZeros.glue (by norm_num) (by norm_num) a43 RH1E6S06.group_044
  have a45 := RS5.BandZeros.glue (by norm_num) (by norm_num) a44 RH1E6S06.group_045
  have a46 := RS5.BandZeros.glue (by norm_num) (by norm_num) a45 RH1E6S06.group_046
  have a47 := RS5.BandZeros.glue (by norm_num) (by norm_num) a46 RH1E6S06.group_047
  have a48 := RS5.BandZeros.glue (by norm_num) (by norm_num) a47 RH1E6S06.group_048
  have a49 := RS5.BandZeros.glue (by norm_num) (by norm_num) a48 RH1E6S06.group_049
  have a50 := RS5.BandZeros.glue (by norm_num) (by norm_num) a49 RH1E6S06.group_050
  have a51 := RS5.BandZeros.glue (by norm_num) (by norm_num) a50 RH1E6S06.group_051
  have a52 := RS5.BandZeros.glue (by norm_num) (by norm_num) a51 RH1E6S06.group_052
  have a53 := RS5.BandZeros.glue (by norm_num) (by norm_num) a52 RH1E6S06.group_053
  have a54 := RS5.BandZeros.glue (by norm_num) (by norm_num) a53 RH1E6S06.group_054
  have a55 := RS5.BandZeros.glue (by norm_num) (by norm_num) a54 RH1E6S06.group_055
  have a56 := RS5.BandZeros.glue (by norm_num) (by norm_num) a55 RH1E6S06.group_056
  have a57 := RS5.BandZeros.glue (by norm_num) (by norm_num) a56 RH1E6S06.group_057
  have a58 := RS5.BandZeros.glue (by norm_num) (by norm_num) a57 RH1E6S06.group_058
  have a59 := RS5.BandZeros.glue (by norm_num) (by norm_num) a58 RH1E6S06.group_059
  have a60 := RS5.BandZeros.glue (by norm_num) (by norm_num) a59 RH1E6S06.group_060
  have a61 := RS5.BandZeros.glue (by norm_num) (by norm_num) a60 RH1E6S06.group_061
  have a62 := RS5.BandZeros.glue (by norm_num) (by norm_num) a61 RH1E6S06.group_062
  have a63 := RS5.BandZeros.glue (by norm_num) (by norm_num) a62 RH1E6S06.group_063
  have a64 := RS5.BandZeros.glue (by norm_num) (by norm_num) a63 RH1E6S06.group_064
  have a65 := RS5.BandZeros.glue (by norm_num) (by norm_num) a64 RH1E6S06.group_065
  have a66 := RS5.BandZeros.glue (by norm_num) (by norm_num) a65 RH1E6S06.group_066
  have a67 := RS5.BandZeros.glue (by norm_num) (by norm_num) a66 RH1E6S06.group_067
  have a68 := RS5.BandZeros.glue (by norm_num) (by norm_num) a67 RH1E6S06.group_068
  have a69 := RS5.BandZeros.glue (by norm_num) (by norm_num) a68 RH1E6S06.group_069
  have a70 := RS5.BandZeros.glue (by norm_num) (by norm_num) a69 RH1E6S06.group_070
  have a71 := RS5.BandZeros.glue (by norm_num) (by norm_num) a70 RH1E6S06.group_071
  have a72 := RS5.BandZeros.glue (by norm_num) (by norm_num) a71 RH1E6S06.group_072
  have a73 := RS5.BandZeros.glue (by norm_num) (by norm_num) a72 RH1E6S06.group_073
  have a74 := RS5.BandZeros.glue (by norm_num) (by norm_num) a73 RH1E6S06.group_074
  have a75 := RS5.BandZeros.glue (by norm_num) (by norm_num) a74 RH1E6S06.group_075
  have a76 := RS5.BandZeros.glue (by norm_num) (by norm_num) a75 RH1E6S06.group_076
  have a77 := RS5.BandZeros.glue (by norm_num) (by norm_num) a76 RH1E6S06.group_077
  have a78 := RS5.BandZeros.glue (by norm_num) (by norm_num) a77 RH1E6S06.group_078
  have a79 := RS5.BandZeros.glue (by norm_num) (by norm_num) a78 RH1E6S06.group_079
  have a80 := RS5.BandZeros.glue (by norm_num) (by norm_num) a79 RH1E6S06.group_080
  have a81 := RS5.BandZeros.glue (by norm_num) (by norm_num) a80 RH1E6S06.group_081
  have a82 := RS5.BandZeros.glue (by norm_num) (by norm_num) a81 RH1E6S06.group_082
  have a83 := RS5.BandZeros.glue (by norm_num) (by norm_num) a82 RH1E6S06.group_083
  have a84 := RS5.BandZeros.glue (by norm_num) (by norm_num) a83 RH1E6S06.group_084
  have a85 := RS5.BandZeros.glue (by norm_num) (by norm_num) a84 RH1E6S06.group_085
  have a86 := RS5.BandZeros.glue (by norm_num) (by norm_num) a85 RH1E6S06.group_086
  have a87 := RS5.BandZeros.glue (by norm_num) (by norm_num) a86 RH1E6S06.group_087
  exact a87
theorem solution : RS5.BandZeros ((26214400000 : ℝ) / 65536) ((29491200000 : ℝ) / 65536) 88501 := by
  apply RH1E6S06.seg <;> assumption
