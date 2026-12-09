-- Prove2me | solution 1 for RH1E6S00.seg
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:43:08.080706+00:00
-- url     : https://prove2.me/submissions/ccad5058-32b9-4a4f-8a5b-0f61efae637d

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
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem RH1E6S00.seg : RS5.BandZeros ((6553600000 : ℝ) / 65536) ((9830400000 : ℝ) / 65536) 78713 := by
  have a0 := RH1E6S00.group_000
  have a1 := RS5.BandZeros.glue (by norm_num) (by norm_num) a0 RH1E6S00.group_001
  have a2 := RS5.BandZeros.glue (by norm_num) (by norm_num) a1 RH1E6S00.group_002
  have a3 := RS5.BandZeros.glue (by norm_num) (by norm_num) a2 RH1E6S00.group_003
  have a4 := RS5.BandZeros.glue (by norm_num) (by norm_num) a3 RH1E6S00.group_004
  have a5 := RS5.BandZeros.glue (by norm_num) (by norm_num) a4 RH1E6S00.group_005
  have a6 := RS5.BandZeros.glue (by norm_num) (by norm_num) a5 RH1E6S00.group_006
  have a7 := RS5.BandZeros.glue (by norm_num) (by norm_num) a6 RH1E6S00.group_007
  have a8 := RS5.BandZeros.glue (by norm_num) (by norm_num) a7 RH1E6S00.group_008
  have a9 := RS5.BandZeros.glue (by norm_num) (by norm_num) a8 RH1E6S00.group_009
  have a10 := RS5.BandZeros.glue (by norm_num) (by norm_num) a9 RH1E6S00.group_010
  have a11 := RS5.BandZeros.glue (by norm_num) (by norm_num) a10 RH1E6S00.group_011
  have a12 := RS5.BandZeros.glue (by norm_num) (by norm_num) a11 RH1E6S00.group_012
  have a13 := RS5.BandZeros.glue (by norm_num) (by norm_num) a12 RH1E6S00.group_013
  have a14 := RS5.BandZeros.glue (by norm_num) (by norm_num) a13 RH1E6S00.group_014
  have a15 := RS5.BandZeros.glue (by norm_num) (by norm_num) a14 RH1E6S00.group_015
  have a16 := RS5.BandZeros.glue (by norm_num) (by norm_num) a15 RH1E6S00.group_016
  have a17 := RS5.BandZeros.glue (by norm_num) (by norm_num) a16 RH1E6S00.group_017
  have a18 := RS5.BandZeros.glue (by norm_num) (by norm_num) a17 RH1E6S00.group_018
  have a19 := RS5.BandZeros.glue (by norm_num) (by norm_num) a18 RH1E6S00.group_019
  have a20 := RS5.BandZeros.glue (by norm_num) (by norm_num) a19 RH1E6S00.group_020
  have a21 := RS5.BandZeros.glue (by norm_num) (by norm_num) a20 RH1E6S00.group_021
  have a22 := RS5.BandZeros.glue (by norm_num) (by norm_num) a21 RH1E6S00.group_022
  have a23 := RS5.BandZeros.glue (by norm_num) (by norm_num) a22 RH1E6S00.group_023
  have a24 := RS5.BandZeros.glue (by norm_num) (by norm_num) a23 RH1E6S00.group_024
  have a25 := RS5.BandZeros.glue (by norm_num) (by norm_num) a24 RH1E6S00.group_025
  have a26 := RS5.BandZeros.glue (by norm_num) (by norm_num) a25 RH1E6S00.group_026
  have a27 := RS5.BandZeros.glue (by norm_num) (by norm_num) a26 RH1E6S00.group_027
  have a28 := RS5.BandZeros.glue (by norm_num) (by norm_num) a27 RH1E6S00.group_028
  have a29 := RS5.BandZeros.glue (by norm_num) (by norm_num) a28 RH1E6S00.group_029
  have a30 := RS5.BandZeros.glue (by norm_num) (by norm_num) a29 RH1E6S00.group_030
  have a31 := RS5.BandZeros.glue (by norm_num) (by norm_num) a30 RH1E6S00.group_031
  have a32 := RS5.BandZeros.glue (by norm_num) (by norm_num) a31 RH1E6S00.group_032
  have a33 := RS5.BandZeros.glue (by norm_num) (by norm_num) a32 RH1E6S00.group_033
  have a34 := RS5.BandZeros.glue (by norm_num) (by norm_num) a33 RH1E6S00.group_034
  have a35 := RS5.BandZeros.glue (by norm_num) (by norm_num) a34 RH1E6S00.group_035
  have a36 := RS5.BandZeros.glue (by norm_num) (by norm_num) a35 RH1E6S00.group_036
  have a37 := RS5.BandZeros.glue (by norm_num) (by norm_num) a36 RH1E6S00.group_037
  have a38 := RS5.BandZeros.glue (by norm_num) (by norm_num) a37 RH1E6S00.group_038
  have a39 := RS5.BandZeros.glue (by norm_num) (by norm_num) a38 RH1E6S00.group_039
  have a40 := RS5.BandZeros.glue (by norm_num) (by norm_num) a39 RH1E6S00.group_040
  have a41 := RS5.BandZeros.glue (by norm_num) (by norm_num) a40 RH1E6S00.group_041
  have a42 := RS5.BandZeros.glue (by norm_num) (by norm_num) a41 RH1E6S00.group_042
  have a43 := RS5.BandZeros.glue (by norm_num) (by norm_num) a42 RH1E6S00.group_043
  have a44 := RS5.BandZeros.glue (by norm_num) (by norm_num) a43 RH1E6S00.group_044
  have a45 := RS5.BandZeros.glue (by norm_num) (by norm_num) a44 RH1E6S00.group_045
  have a46 := RS5.BandZeros.glue (by norm_num) (by norm_num) a45 RH1E6S00.group_046
  have a47 := RS5.BandZeros.glue (by norm_num) (by norm_num) a46 RH1E6S00.group_047
  have a48 := RS5.BandZeros.glue (by norm_num) (by norm_num) a47 RH1E6S00.group_048
  have a49 := RS5.BandZeros.glue (by norm_num) (by norm_num) a48 RH1E6S00.group_049
  have a50 := RS5.BandZeros.glue (by norm_num) (by norm_num) a49 RH1E6S00.group_050
  have a51 := RS5.BandZeros.glue (by norm_num) (by norm_num) a50 RH1E6S00.group_051
  have a52 := RS5.BandZeros.glue (by norm_num) (by norm_num) a51 RH1E6S00.group_052
  have a53 := RS5.BandZeros.glue (by norm_num) (by norm_num) a52 RH1E6S00.group_053
  have a54 := RS5.BandZeros.glue (by norm_num) (by norm_num) a53 RH1E6S00.group_054
  have a55 := RS5.BandZeros.glue (by norm_num) (by norm_num) a54 RH1E6S00.group_055
  have a56 := RS5.BandZeros.glue (by norm_num) (by norm_num) a55 RH1E6S00.group_056
  have a57 := RS5.BandZeros.glue (by norm_num) (by norm_num) a56 RH1E6S00.group_057
  have a58 := RS5.BandZeros.glue (by norm_num) (by norm_num) a57 RH1E6S00.group_058
  have a59 := RS5.BandZeros.glue (by norm_num) (by norm_num) a58 RH1E6S00.group_059
  have a60 := RS5.BandZeros.glue (by norm_num) (by norm_num) a59 RH1E6S00.group_060
  have a61 := RS5.BandZeros.glue (by norm_num) (by norm_num) a60 RH1E6S00.group_061
  have a62 := RS5.BandZeros.glue (by norm_num) (by norm_num) a61 RH1E6S00.group_062
  have a63 := RS5.BandZeros.glue (by norm_num) (by norm_num) a62 RH1E6S00.group_063
  have a64 := RS5.BandZeros.glue (by norm_num) (by norm_num) a63 RH1E6S00.group_064
  have a65 := RS5.BandZeros.glue (by norm_num) (by norm_num) a64 RH1E6S00.group_065
  have a66 := RS5.BandZeros.glue (by norm_num) (by norm_num) a65 RH1E6S00.group_066
  have a67 := RS5.BandZeros.glue (by norm_num) (by norm_num) a66 RH1E6S00.group_067
  have a68 := RS5.BandZeros.glue (by norm_num) (by norm_num) a67 RH1E6S00.group_068
  have a69 := RS5.BandZeros.glue (by norm_num) (by norm_num) a68 RH1E6S00.group_069
  have a70 := RS5.BandZeros.glue (by norm_num) (by norm_num) a69 RH1E6S00.group_070
  have a71 := RS5.BandZeros.glue (by norm_num) (by norm_num) a70 RH1E6S00.group_071
  have a72 := RS5.BandZeros.glue (by norm_num) (by norm_num) a71 RH1E6S00.group_072
  have a73 := RS5.BandZeros.glue (by norm_num) (by norm_num) a72 RH1E6S00.group_073
  have a74 := RS5.BandZeros.glue (by norm_num) (by norm_num) a73 RH1E6S00.group_074
  have a75 := RS5.BandZeros.glue (by norm_num) (by norm_num) a74 RH1E6S00.group_075
  have a76 := RS5.BandZeros.glue (by norm_num) (by norm_num) a75 RH1E6S00.group_076
  have a77 := RS5.BandZeros.glue (by norm_num) (by norm_num) a76 RH1E6S00.group_077
  exact a77
theorem solution : RS5.BandZeros ((6553600000 : ℝ) / 65536) ((9830400000 : ℝ) / 65536) 78713 := by
  apply RH1E6S00.seg <;> assumption
