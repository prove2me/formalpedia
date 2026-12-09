-- Prove2me | solution 1 for RH1E6S13.seg
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:39:56.616212+00:00
-- url     : https://prove2.me/submissions/620e5474-a10e-405a-98b4-7bbd13c5705f

import Theorems.hex_aa.hex_2e.Thm_RH1E6S13_group_000
import Theorems.hex_69.hex_5e.Thm_RH1E6S13_group_001
import Theorems.hex_2b.hex_ee.Thm_RH1E6S13_group_002
import Theorems.hex_e1.hex_a6.Thm_RH1E6S13_group_003
import Theorems.hex_9b.hex_06.Thm_RH1E6S13_group_004
import Theorems.hex_1a.hex_c0.Thm_RH1E6S13_group_005
import Theorems.hex_40.hex_c9.Thm_RH1E6S13_group_006
import Theorems.hex_c8.hex_6b.Thm_RH1E6S13_group_007
import Theorems.hex_62.hex_77.Thm_RH1E6S13_group_008
import Theorems.hex_08.hex_b9.Thm_RH1E6S13_group_009
import Theorems.hex_8d.hex_e5.Thm_RH1E6S13_group_010
import Theorems.hex_b4.hex_09.Thm_RH1E6S13_group_011
import Theorems.hex_ee.hex_2e.Thm_RH1E6S13_group_012
import Theorems.hex_5b.hex_c5.Thm_RH1E6S13_group_013
import Theorems.hex_0b.hex_99.Thm_RH1E6S13_group_014
import Theorems.hex_a1.hex_2c.Thm_RH1E6S13_group_015
import Theorems.hex_6c.hex_76.Thm_RH1E6S13_group_016
import Theorems.hex_cc.hex_4a.Thm_RH1E6S13_group_017
import Theorems.hex_ba.hex_8f.Thm_RH1E6S13_group_018
import Theorems.hex_91.hex_52.Thm_RH1E6S13_group_019
import Theorems.hex_40.hex_6a.Thm_RH1E6S13_group_020
import Theorems.hex_be.hex_52.Thm_RH1E6S13_group_021
import Theorems.hex_70.hex_4c.Thm_RH1E6S13_group_022
import Theorems.hex_bb.hex_21.Thm_RH1E6S13_group_023
import Theorems.hex_ca.hex_6b.Thm_RH1E6S13_group_024
import Theorems.hex_16.hex_c8.Thm_RH1E6S13_group_025
import Theorems.hex_75.hex_60.Thm_RH1E6S13_group_026
import Theorems.hex_b8.hex_9e.Thm_RH1E6S13_group_027
import Theorems.hex_5e.hex_d8.Thm_RH1E6S13_group_028
import Theorems.hex_82.hex_73.Thm_RH1E6S13_group_029
import Theorems.hex_9c.hex_ca.Thm_RH1E6S13_group_030
import Theorems.hex_e8.hex_66.Thm_RH1E6S13_group_031
import Theorems.hex_15.hex_4d.Thm_RH1E6S13_group_032
import Theorems.hex_00.hex_d6.Thm_RH1E6S13_group_033
import Theorems.hex_67.hex_0a.Thm_RH1E6S13_group_034
import Theorems.hex_6d.hex_50.Thm_RH1E6S13_group_035
import Theorems.hex_4a.hex_f2.Thm_RH1E6S13_group_036
import Theorems.hex_47.hex_0a.Thm_RH1E6S13_group_037
import Theorems.hex_ea.hex_bf.Thm_RH1E6S13_group_038
import Theorems.hex_ec.hex_34.Thm_RH1E6S13_group_039
import Theorems.hex_81.hex_ba.Thm_RH1E6S13_group_040
import Theorems.hex_68.hex_19.Thm_RH1E6S13_group_041
import Theorems.hex_24.hex_a8.Thm_RH1E6S13_group_042
import Theorems.hex_ec.hex_61.Thm_RH1E6S13_group_043
import Theorems.hex_6d.hex_01.Thm_RH1E6S13_group_044
import Theorems.hex_2b.hex_9a.Thm_RH1E6S13_group_045
import Theorems.hex_d6.hex_3f.Thm_RH1E6S13_group_046
import Theorems.hex_bc.hex_8d.Thm_RH1E6S13_group_047
import Theorems.hex_67.hex_6b.Thm_RH1E6S13_group_048
import Theorems.hex_e7.hex_60.Thm_RH1E6S13_group_049
import Theorems.hex_e8.hex_07.Thm_RH1E6S13_group_050
import Theorems.hex_a3.hex_c3.Thm_RH1E6S13_group_051
import Theorems.hex_d8.hex_9e.Thm_RH1E6S13_group_052
import Theorems.hex_20.hex_0f.Thm_RH1E6S13_group_053
import Theorems.hex_fa.hex_b5.Thm_RH1E6S13_group_054
import Theorems.hex_20.hex_2d.Thm_RH1E6S13_group_055
import Theorems.hex_a8.hex_c0.Thm_RH1E6S13_group_056
import Theorems.hex_ca.hex_a0.Thm_RH1E6S13_group_057
import Theorems.hex_78.hex_ad.Thm_RH1E6S13_group_058
import Theorems.hex_65.hex_9d.Thm_RH1E6S13_group_059
import Theorems.hex_51.hex_db.Thm_RH1E6S13_group_060
import Theorems.hex_1b.hex_d6.Thm_RH1E6S13_group_061
import Theorems.hex_ea.hex_7b.Thm_RH1E6S13_group_062
import Theorems.hex_4e.hex_25.Thm_RH1E6S13_group_063
import Theorems.hex_0b.hex_17.Thm_RH1E6S13_group_064
import Theorems.hex_95.hex_5f.Thm_RH1E6S13_group_065
import Theorems.hex_59.hex_9a.Thm_RH1E6S13_group_066
import Theorems.hex_a6.hex_db.Thm_RH1E6S13_group_067
import Theorems.hex_55.hex_f1.Thm_RH1E6S13_group_068
import Theorems.hex_6b.hex_84.Thm_RH1E6S13_group_069
import Theorems.hex_84.hex_d5.Thm_RH1E6S13_group_070
import Theorems.hex_f1.hex_f2.Thm_RH1E6S13_group_071
import Theorems.hex_94.hex_1a.Thm_RH1E6S13_group_072
import Theorems.hex_99.hex_93.Thm_RH1E6S13_group_073
import Theorems.hex_f7.hex_ba.Thm_RH1E6S13_group_074
import Theorems.hex_ab.hex_08.Thm_RH1E6S13_group_075
import Theorems.hex_ce.hex_0d.Thm_RH1E6S13_group_076
import Theorems.hex_29.hex_f2.Thm_RH1E6S13_group_077
import Theorems.hex_36.hex_50.Thm_RH1E6S13_group_078
import Theorems.hex_20.hex_cc.Thm_RH1E6S13_group_079
import Theorems.hex_8c.hex_99.Thm_RH1E6S13_group_080
import Theorems.hex_6e.hex_05.Thm_RH1E6S13_group_081
import Theorems.hex_40.hex_8d.Thm_RH1E6S13_group_082
import Theorems.hex_a1.hex_6a.Thm_RH1E6S13_group_083
import Theorems.hex_de.hex_45.Thm_RH1E6S13_group_084
import Theorems.hex_61.hex_56.Thm_RH1E6S13_group_085
import Theorems.hex_ea.hex_ba.Thm_RH1E6S13_group_086
import Theorems.hex_db.hex_71.Thm_RH1E6S13_group_087
import Theorems.hex_21.hex_68.Thm_RH1E6S13_group_088
import Theorems.hex_ba.hex_af.Thm_RH1E6S13_group_089
import Theorems.hex_a9.hex_de.Thm_RH1E6S13_group_090
import Theorems.hex_3a.hex_c6.Thm_RH1E6S13_group_091
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem RH1E6S13.seg : RS5.BandZeros ((49152000000 : ℝ) / 65536) ((52428800000 : ℝ) / 65536) 93285 := by
  have a0 := RH1E6S13.group_000
  have a1 := RS5.BandZeros.glue (by norm_num) (by norm_num) a0 RH1E6S13.group_001
  have a2 := RS5.BandZeros.glue (by norm_num) (by norm_num) a1 RH1E6S13.group_002
  have a3 := RS5.BandZeros.glue (by norm_num) (by norm_num) a2 RH1E6S13.group_003
  have a4 := RS5.BandZeros.glue (by norm_num) (by norm_num) a3 RH1E6S13.group_004
  have a5 := RS5.BandZeros.glue (by norm_num) (by norm_num) a4 RH1E6S13.group_005
  have a6 := RS5.BandZeros.glue (by norm_num) (by norm_num) a5 RH1E6S13.group_006
  have a7 := RS5.BandZeros.glue (by norm_num) (by norm_num) a6 RH1E6S13.group_007
  have a8 := RS5.BandZeros.glue (by norm_num) (by norm_num) a7 RH1E6S13.group_008
  have a9 := RS5.BandZeros.glue (by norm_num) (by norm_num) a8 RH1E6S13.group_009
  have a10 := RS5.BandZeros.glue (by norm_num) (by norm_num) a9 RH1E6S13.group_010
  have a11 := RS5.BandZeros.glue (by norm_num) (by norm_num) a10 RH1E6S13.group_011
  have a12 := RS5.BandZeros.glue (by norm_num) (by norm_num) a11 RH1E6S13.group_012
  have a13 := RS5.BandZeros.glue (by norm_num) (by norm_num) a12 RH1E6S13.group_013
  have a14 := RS5.BandZeros.glue (by norm_num) (by norm_num) a13 RH1E6S13.group_014
  have a15 := RS5.BandZeros.glue (by norm_num) (by norm_num) a14 RH1E6S13.group_015
  have a16 := RS5.BandZeros.glue (by norm_num) (by norm_num) a15 RH1E6S13.group_016
  have a17 := RS5.BandZeros.glue (by norm_num) (by norm_num) a16 RH1E6S13.group_017
  have a18 := RS5.BandZeros.glue (by norm_num) (by norm_num) a17 RH1E6S13.group_018
  have a19 := RS5.BandZeros.glue (by norm_num) (by norm_num) a18 RH1E6S13.group_019
  have a20 := RS5.BandZeros.glue (by norm_num) (by norm_num) a19 RH1E6S13.group_020
  have a21 := RS5.BandZeros.glue (by norm_num) (by norm_num) a20 RH1E6S13.group_021
  have a22 := RS5.BandZeros.glue (by norm_num) (by norm_num) a21 RH1E6S13.group_022
  have a23 := RS5.BandZeros.glue (by norm_num) (by norm_num) a22 RH1E6S13.group_023
  have a24 := RS5.BandZeros.glue (by norm_num) (by norm_num) a23 RH1E6S13.group_024
  have a25 := RS5.BandZeros.glue (by norm_num) (by norm_num) a24 RH1E6S13.group_025
  have a26 := RS5.BandZeros.glue (by norm_num) (by norm_num) a25 RH1E6S13.group_026
  have a27 := RS5.BandZeros.glue (by norm_num) (by norm_num) a26 RH1E6S13.group_027
  have a28 := RS5.BandZeros.glue (by norm_num) (by norm_num) a27 RH1E6S13.group_028
  have a29 := RS5.BandZeros.glue (by norm_num) (by norm_num) a28 RH1E6S13.group_029
  have a30 := RS5.BandZeros.glue (by norm_num) (by norm_num) a29 RH1E6S13.group_030
  have a31 := RS5.BandZeros.glue (by norm_num) (by norm_num) a30 RH1E6S13.group_031
  have a32 := RS5.BandZeros.glue (by norm_num) (by norm_num) a31 RH1E6S13.group_032
  have a33 := RS5.BandZeros.glue (by norm_num) (by norm_num) a32 RH1E6S13.group_033
  have a34 := RS5.BandZeros.glue (by norm_num) (by norm_num) a33 RH1E6S13.group_034
  have a35 := RS5.BandZeros.glue (by norm_num) (by norm_num) a34 RH1E6S13.group_035
  have a36 := RS5.BandZeros.glue (by norm_num) (by norm_num) a35 RH1E6S13.group_036
  have a37 := RS5.BandZeros.glue (by norm_num) (by norm_num) a36 RH1E6S13.group_037
  have a38 := RS5.BandZeros.glue (by norm_num) (by norm_num) a37 RH1E6S13.group_038
  have a39 := RS5.BandZeros.glue (by norm_num) (by norm_num) a38 RH1E6S13.group_039
  have a40 := RS5.BandZeros.glue (by norm_num) (by norm_num) a39 RH1E6S13.group_040
  have a41 := RS5.BandZeros.glue (by norm_num) (by norm_num) a40 RH1E6S13.group_041
  have a42 := RS5.BandZeros.glue (by norm_num) (by norm_num) a41 RH1E6S13.group_042
  have a43 := RS5.BandZeros.glue (by norm_num) (by norm_num) a42 RH1E6S13.group_043
  have a44 := RS5.BandZeros.glue (by norm_num) (by norm_num) a43 RH1E6S13.group_044
  have a45 := RS5.BandZeros.glue (by norm_num) (by norm_num) a44 RH1E6S13.group_045
  have a46 := RS5.BandZeros.glue (by norm_num) (by norm_num) a45 RH1E6S13.group_046
  have a47 := RS5.BandZeros.glue (by norm_num) (by norm_num) a46 RH1E6S13.group_047
  have a48 := RS5.BandZeros.glue (by norm_num) (by norm_num) a47 RH1E6S13.group_048
  have a49 := RS5.BandZeros.glue (by norm_num) (by norm_num) a48 RH1E6S13.group_049
  have a50 := RS5.BandZeros.glue (by norm_num) (by norm_num) a49 RH1E6S13.group_050
  have a51 := RS5.BandZeros.glue (by norm_num) (by norm_num) a50 RH1E6S13.group_051
  have a52 := RS5.BandZeros.glue (by norm_num) (by norm_num) a51 RH1E6S13.group_052
  have a53 := RS5.BandZeros.glue (by norm_num) (by norm_num) a52 RH1E6S13.group_053
  have a54 := RS5.BandZeros.glue (by norm_num) (by norm_num) a53 RH1E6S13.group_054
  have a55 := RS5.BandZeros.glue (by norm_num) (by norm_num) a54 RH1E6S13.group_055
  have a56 := RS5.BandZeros.glue (by norm_num) (by norm_num) a55 RH1E6S13.group_056
  have a57 := RS5.BandZeros.glue (by norm_num) (by norm_num) a56 RH1E6S13.group_057
  have a58 := RS5.BandZeros.glue (by norm_num) (by norm_num) a57 RH1E6S13.group_058
  have a59 := RS5.BandZeros.glue (by norm_num) (by norm_num) a58 RH1E6S13.group_059
  have a60 := RS5.BandZeros.glue (by norm_num) (by norm_num) a59 RH1E6S13.group_060
  have a61 := RS5.BandZeros.glue (by norm_num) (by norm_num) a60 RH1E6S13.group_061
  have a62 := RS5.BandZeros.glue (by norm_num) (by norm_num) a61 RH1E6S13.group_062
  have a63 := RS5.BandZeros.glue (by norm_num) (by norm_num) a62 RH1E6S13.group_063
  have a64 := RS5.BandZeros.glue (by norm_num) (by norm_num) a63 RH1E6S13.group_064
  have a65 := RS5.BandZeros.glue (by norm_num) (by norm_num) a64 RH1E6S13.group_065
  have a66 := RS5.BandZeros.glue (by norm_num) (by norm_num) a65 RH1E6S13.group_066
  have a67 := RS5.BandZeros.glue (by norm_num) (by norm_num) a66 RH1E6S13.group_067
  have a68 := RS5.BandZeros.glue (by norm_num) (by norm_num) a67 RH1E6S13.group_068
  have a69 := RS5.BandZeros.glue (by norm_num) (by norm_num) a68 RH1E6S13.group_069
  have a70 := RS5.BandZeros.glue (by norm_num) (by norm_num) a69 RH1E6S13.group_070
  have a71 := RS5.BandZeros.glue (by norm_num) (by norm_num) a70 RH1E6S13.group_071
  have a72 := RS5.BandZeros.glue (by norm_num) (by norm_num) a71 RH1E6S13.group_072
  have a73 := RS5.BandZeros.glue (by norm_num) (by norm_num) a72 RH1E6S13.group_073
  have a74 := RS5.BandZeros.glue (by norm_num) (by norm_num) a73 RH1E6S13.group_074
  have a75 := RS5.BandZeros.glue (by norm_num) (by norm_num) a74 RH1E6S13.group_075
  have a76 := RS5.BandZeros.glue (by norm_num) (by norm_num) a75 RH1E6S13.group_076
  have a77 := RS5.BandZeros.glue (by norm_num) (by norm_num) a76 RH1E6S13.group_077
  have a78 := RS5.BandZeros.glue (by norm_num) (by norm_num) a77 RH1E6S13.group_078
  have a79 := RS5.BandZeros.glue (by norm_num) (by norm_num) a78 RH1E6S13.group_079
  have a80 := RS5.BandZeros.glue (by norm_num) (by norm_num) a79 RH1E6S13.group_080
  have a81 := RS5.BandZeros.glue (by norm_num) (by norm_num) a80 RH1E6S13.group_081
  have a82 := RS5.BandZeros.glue (by norm_num) (by norm_num) a81 RH1E6S13.group_082
  have a83 := RS5.BandZeros.glue (by norm_num) (by norm_num) a82 RH1E6S13.group_083
  have a84 := RS5.BandZeros.glue (by norm_num) (by norm_num) a83 RH1E6S13.group_084
  have a85 := RS5.BandZeros.glue (by norm_num) (by norm_num) a84 RH1E6S13.group_085
  have a86 := RS5.BandZeros.glue (by norm_num) (by norm_num) a85 RH1E6S13.group_086
  have a87 := RS5.BandZeros.glue (by norm_num) (by norm_num) a86 RH1E6S13.group_087
  have a88 := RS5.BandZeros.glue (by norm_num) (by norm_num) a87 RH1E6S13.group_088
  have a89 := RS5.BandZeros.glue (by norm_num) (by norm_num) a88 RH1E6S13.group_089
  have a90 := RS5.BandZeros.glue (by norm_num) (by norm_num) a89 RH1E6S13.group_090
  have a91 := RS5.BandZeros.glue (by norm_num) (by norm_num) a90 RH1E6S13.group_091
  exact a91
theorem solution : RS5.BandZeros ((49152000000 : ℝ) / 65536) ((52428800000 : ℝ) / 65536) 93285 := by
  apply RH1E6S13.seg <;> assumption
