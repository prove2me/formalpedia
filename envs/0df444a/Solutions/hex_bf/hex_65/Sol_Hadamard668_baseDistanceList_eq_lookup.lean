-- Prove2me | solution 1 for Hadamard668.baseDistanceList_eq_lookup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:01:47.192773+00:00
-- url     : https://prove2.me/submissions/c5425a7a-6737-4ad5-9a63-75d7318ac77e

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Theorems.hex_95.hex_23.Thm_Hadamard668_baseListTable_0_0_0_left
import Theorems.hex_41.hex_c0.Thm_Hadamard668_baseListTable_0_0_0_right
import Theorems.hex_be.hex_cc.Thm_Hadamard668_baseListTable_0_0_1_left
import Theorems.hex_66.hex_b4.Thm_Hadamard668_baseListTable_0_0_1_right
import Theorems.hex_ff.hex_26.Thm_Hadamard668_baseListTable_0_0_2_left
import Theorems.hex_5d.hex_a4.Thm_Hadamard668_baseListTable_0_0_2_right
import Theorems.hex_a2.hex_8a.Thm_Hadamard668_baseListTable_0_0_3_left
import Theorems.hex_53.hex_83.Thm_Hadamard668_baseListTable_0_0_3_right
import Theorems.hex_dd.hex_69.Thm_Hadamard668_baseListTable_0_1_0_left
import Theorems.hex_76.hex_b4.Thm_Hadamard668_baseListTable_0_1_0_right
import Theorems.hex_a2.hex_d8.Thm_Hadamard668_baseListTable_0_1_1_left
import Theorems.hex_d5.hex_53.Thm_Hadamard668_baseListTable_0_1_1_right
import Theorems.hex_b5.hex_86.Thm_Hadamard668_baseListTable_0_1_2_left
import Theorems.hex_69.hex_5a.Thm_Hadamard668_baseListTable_0_1_2_right
import Theorems.hex_97.hex_6e.Thm_Hadamard668_baseListTable_0_1_3_left
import Theorems.hex_22.hex_16.Thm_Hadamard668_baseListTable_0_1_3_right
import Theorems.hex_29.hex_f7.Thm_Hadamard668_baseListTable_0_2_0_left
import Theorems.hex_f5.hex_6d.Thm_Hadamard668_baseListTable_0_2_0_right
import Theorems.hex_be.hex_1b.Thm_Hadamard668_baseListTable_0_2_1_left
import Theorems.hex_53.hex_85.Thm_Hadamard668_baseListTable_0_2_1_right
import Theorems.hex_23.hex_47.Thm_Hadamard668_baseListTable_0_2_2_left
import Theorems.hex_b2.hex_0e.Thm_Hadamard668_baseListTable_0_2_2_right
import Theorems.hex_55.hex_53.Thm_Hadamard668_baseListTable_0_2_3_left
import Theorems.hex_13.hex_dc.Thm_Hadamard668_baseListTable_0_2_3_right
import Theorems.hex_0d.hex_de.Thm_Hadamard668_baseListTable_0_3_0_left
import Theorems.hex_22.hex_cb.Thm_Hadamard668_baseListTable_0_3_0_right
import Theorems.hex_fb.hex_da.Thm_Hadamard668_baseListTable_0_3_1_left
import Theorems.hex_e6.hex_cb.Thm_Hadamard668_baseListTable_0_3_1_right
import Theorems.hex_9d.hex_90.Thm_Hadamard668_baseListTable_0_3_2_left
import Theorems.hex_64.hex_59.Thm_Hadamard668_baseListTable_0_3_2_right
import Theorems.hex_ff.hex_7f.Thm_Hadamard668_baseListTable_0_3_3_left
import Theorems.hex_bb.hex_22.Thm_Hadamard668_baseListTable_0_3_3_right
import Theorems.hex_cd.hex_7a.Thm_Hadamard668_baseListTable_1_0_0_left
import Theorems.hex_82.hex_8f.Thm_Hadamard668_baseListTable_1_0_0_right
import Theorems.hex_e1.hex_a8.Thm_Hadamard668_baseListTable_1_0_1_left
import Theorems.hex_dd.hex_9f.Thm_Hadamard668_baseListTable_1_0_1_right
import Theorems.hex_aa.hex_48.Thm_Hadamard668_baseListTable_1_0_2_left
import Theorems.hex_bd.hex_29.Thm_Hadamard668_baseListTable_1_0_2_right
import Theorems.hex_d6.hex_54.Thm_Hadamard668_baseListTable_1_0_3_left
import Theorems.hex_04.hex_ba.Thm_Hadamard668_baseListTable_1_0_3_right
import Theorems.hex_3e.hex_c1.Thm_Hadamard668_baseListTable_1_1_0_left
import Theorems.hex_1f.hex_26.Thm_Hadamard668_baseListTable_1_1_0_right
import Theorems.hex_d7.hex_78.Thm_Hadamard668_baseListTable_1_1_1_left
import Theorems.hex_03.hex_32.Thm_Hadamard668_baseListTable_1_1_1_right
import Theorems.hex_23.hex_a2.Thm_Hadamard668_baseListTable_1_1_2_left
import Theorems.hex_67.hex_94.Thm_Hadamard668_baseListTable_1_1_2_right
import Theorems.hex_2c.hex_93.Thm_Hadamard668_baseListTable_1_1_3_left
import Theorems.hex_39.hex_09.Thm_Hadamard668_baseListTable_1_1_3_right
import Theorems.hex_6f.hex_0c.Thm_Hadamard668_baseListTable_1_2_0_left
import Theorems.hex_f0.hex_15.Thm_Hadamard668_baseListTable_1_2_0_right
import Theorems.hex_f2.hex_14.Thm_Hadamard668_baseListTable_1_2_1_left
import Theorems.hex_7f.hex_b2.Thm_Hadamard668_baseListTable_1_2_1_right
import Theorems.hex_80.hex_3b.Thm_Hadamard668_baseListTable_1_2_2_left
import Theorems.hex_10.hex_e3.Thm_Hadamard668_baseListTable_1_2_2_right
import Theorems.hex_51.hex_76.Thm_Hadamard668_baseListTable_1_2_3_left
import Theorems.hex_d2.hex_fa.Thm_Hadamard668_baseListTable_1_2_3_right
import Theorems.hex_b6.hex_f2.Thm_Hadamard668_baseListTable_1_3_0_left
import Theorems.hex_15.hex_df.Thm_Hadamard668_baseListTable_1_3_0_right
import Theorems.hex_5f.hex_99.Thm_Hadamard668_baseListTable_1_3_1_left
import Theorems.hex_2e.hex_ee.Thm_Hadamard668_baseListTable_1_3_1_right
import Theorems.hex_0c.hex_76.Thm_Hadamard668_baseListTable_1_3_2_left
import Theorems.hex_5e.hex_6e.Thm_Hadamard668_baseListTable_1_3_2_right
import Theorems.hex_e4.hex_32.Thm_Hadamard668_baseListTable_1_3_3_left
import Theorems.hex_9a.hex_fc.Thm_Hadamard668_baseListTable_1_3_3_right
import Theorems.hex_38.hex_2d.Thm_Hadamard668_baseListTable_2_0_0_left
import Theorems.hex_c5.hex_e1.Thm_Hadamard668_baseListTable_2_0_0_right
import Theorems.hex_b2.hex_7b.Thm_Hadamard668_baseListTable_2_0_1_left
import Theorems.hex_4d.hex_af.Thm_Hadamard668_baseListTable_2_0_1_right
import Theorems.hex_d1.hex_c7.Thm_Hadamard668_baseListTable_2_0_2_left
import Theorems.hex_15.hex_e8.Thm_Hadamard668_baseListTable_2_0_2_right
import Theorems.hex_5f.hex_e3.Thm_Hadamard668_baseListTable_2_0_3_left
import Theorems.hex_4b.hex_25.Thm_Hadamard668_baseListTable_2_0_3_right
import Theorems.hex_e8.hex_13.Thm_Hadamard668_baseListTable_2_1_0_left
import Theorems.hex_75.hex_5d.Thm_Hadamard668_baseListTable_2_1_0_right
import Theorems.hex_32.hex_9e.Thm_Hadamard668_baseListTable_2_1_1_left
import Theorems.hex_01.hex_66.Thm_Hadamard668_baseListTable_2_1_1_right
import Theorems.hex_5d.hex_a1.Thm_Hadamard668_baseListTable_2_1_2_left
import Theorems.hex_7e.hex_65.Thm_Hadamard668_baseListTable_2_1_2_right
import Theorems.hex_9a.hex_e1.Thm_Hadamard668_baseListTable_2_1_3_left
import Theorems.hex_27.hex_e7.Thm_Hadamard668_baseListTable_2_1_3_right
import Theorems.hex_6e.hex_49.Thm_Hadamard668_baseListTable_2_2_0_left
import Theorems.hex_34.hex_04.Thm_Hadamard668_baseListTable_2_2_0_right
import Theorems.hex_e7.hex_65.Thm_Hadamard668_baseListTable_2_2_1_left
import Theorems.hex_12.hex_e9.Thm_Hadamard668_baseListTable_2_2_1_right
import Theorems.hex_7e.hex_64.Thm_Hadamard668_baseListTable_2_2_2_left
import Theorems.hex_df.hex_c1.Thm_Hadamard668_baseListTable_2_2_2_right
import Theorems.hex_e4.hex_f1.Thm_Hadamard668_baseListTable_2_2_3_left
import Theorems.hex_20.hex_8e.Thm_Hadamard668_baseListTable_2_2_3_right
import Theorems.hex_18.hex_20.Thm_Hadamard668_baseListTable_2_3_0_left
import Theorems.hex_52.hex_79.Thm_Hadamard668_baseListTable_2_3_0_right
import Theorems.hex_f9.hex_2b.Thm_Hadamard668_baseListTable_2_3_1_left
import Theorems.hex_5f.hex_6b.Thm_Hadamard668_baseListTable_2_3_1_right
import Theorems.hex_c4.hex_33.Thm_Hadamard668_baseListTable_2_3_2_left
import Theorems.hex_70.hex_bf.Thm_Hadamard668_baseListTable_2_3_2_right
import Theorems.hex_ad.hex_d7.Thm_Hadamard668_baseListTable_2_3_3_left
import Theorems.hex_53.hex_aa.Thm_Hadamard668_baseListTable_2_3_3_right
import Theorems.hex_5d.hex_90.Thm_Hadamard668_baseListTable_3_0_0_left
import Theorems.hex_84.hex_b2.Thm_Hadamard668_baseListTable_3_0_0_right
import Theorems.hex_13.hex_80.Thm_Hadamard668_baseListTable_3_0_1_left
import Theorems.hex_ec.hex_e5.Thm_Hadamard668_baseListTable_3_0_1_right
import Theorems.hex_84.hex_98.Thm_Hadamard668_baseListTable_3_0_2_left
import Theorems.hex_c1.hex_ba.Thm_Hadamard668_baseListTable_3_0_2_right
import Theorems.hex_52.hex_d0.Thm_Hadamard668_baseListTable_3_0_3_left
import Theorems.hex_b8.hex_a2.Thm_Hadamard668_baseListTable_3_0_3_right
import Theorems.hex_6e.hex_db.Thm_Hadamard668_baseListTable_3_1_0_left
import Theorems.hex_85.hex_41.Thm_Hadamard668_baseListTable_3_1_0_right
import Theorems.hex_db.hex_a4.Thm_Hadamard668_baseListTable_3_1_1_left
import Theorems.hex_ba.hex_d0.Thm_Hadamard668_baseListTable_3_1_1_right
import Theorems.hex_fa.hex_ac.Thm_Hadamard668_baseListTable_3_1_2_left
import Theorems.hex_fb.hex_68.Thm_Hadamard668_baseListTable_3_1_2_right
import Theorems.hex_9d.hex_e7.Thm_Hadamard668_baseListTable_3_1_3_left
import Theorems.hex_94.hex_20.Thm_Hadamard668_baseListTable_3_1_3_right
import Theorems.hex_d0.hex_6c.Thm_Hadamard668_baseListTable_3_2_0_left
import Theorems.hex_b3.hex_a6.Thm_Hadamard668_baseListTable_3_2_0_right
import Theorems.hex_6c.hex_c0.Thm_Hadamard668_baseListTable_3_2_1_left
import Theorems.hex_ed.hex_7c.Thm_Hadamard668_baseListTable_3_2_1_right
import Theorems.hex_c5.hex_be.Thm_Hadamard668_baseListTable_3_2_2_left
import Theorems.hex_fd.hex_5d.Thm_Hadamard668_baseListTable_3_2_2_right
import Theorems.hex_8f.hex_ce.Thm_Hadamard668_baseListTable_3_2_3_left
import Theorems.hex_be.hex_17.Thm_Hadamard668_baseListTable_3_2_3_right
import Theorems.hex_b1.hex_40.Thm_Hadamard668_baseListTable_3_3_0_left
import Theorems.hex_a7.hex_99.Thm_Hadamard668_baseListTable_3_3_0_right
import Theorems.hex_a8.hex_7f.Thm_Hadamard668_baseListTable_3_3_1_left
import Theorems.hex_d8.hex_80.Thm_Hadamard668_baseListTable_3_3_1_right
import Theorems.hex_41.hex_d2.Thm_Hadamard668_baseListTable_3_3_2_left
import Theorems.hex_0b.hex_43.Thm_Hadamard668_baseListTable_3_3_2_right
import Theorems.hex_27.hex_71.Thm_Hadamard668_baseListTable_3_3_3_left
import Theorems.hex_6b.hex_0e.Thm_Hadamard668_baseListTable_3_3_3_right


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b q k : Nat} {right : Bool}
    (ha : a < 4) (hb : b < 4) (hq : q < 4) (hk : k < 166) :
    baseDistanceList a b q right k = baseLookupList a b q right k := by
  interval_cases a <;> interval_cases b <;> interval_cases q <;>
    cases right <;>
    simp [baseDistanceList, baseLookupList, Nat.mod_eq_of_lt hk,
      baseListTable_0_0_0_left,
      baseListTable_0_0_0_right,
      baseListTable_0_0_1_left,
      baseListTable_0_0_1_right,
      baseListTable_0_0_2_left,
      baseListTable_0_0_2_right,
      baseListTable_0_0_3_left,
      baseListTable_0_0_3_right,
      baseListTable_0_1_0_left,
      baseListTable_0_1_0_right,
      baseListTable_0_1_1_left,
      baseListTable_0_1_1_right,
      baseListTable_0_1_2_left,
      baseListTable_0_1_2_right,
      baseListTable_0_1_3_left,
      baseListTable_0_1_3_right,
      baseListTable_0_2_0_left,
      baseListTable_0_2_0_right,
      baseListTable_0_2_1_left,
      baseListTable_0_2_1_right,
      baseListTable_0_2_2_left,
      baseListTable_0_2_2_right,
      baseListTable_0_2_3_left,
      baseListTable_0_2_3_right,
      baseListTable_0_3_0_left,
      baseListTable_0_3_0_right,
      baseListTable_0_3_1_left,
      baseListTable_0_3_1_right,
      baseListTable_0_3_2_left,
      baseListTable_0_3_2_right,
      baseListTable_0_3_3_left,
      baseListTable_0_3_3_right,
      baseListTable_1_0_0_left,
      baseListTable_1_0_0_right,
      baseListTable_1_0_1_left,
      baseListTable_1_0_1_right,
      baseListTable_1_0_2_left,
      baseListTable_1_0_2_right,
      baseListTable_1_0_3_left,
      baseListTable_1_0_3_right,
      baseListTable_1_1_0_left,
      baseListTable_1_1_0_right,
      baseListTable_1_1_1_left,
      baseListTable_1_1_1_right,
      baseListTable_1_1_2_left,
      baseListTable_1_1_2_right,
      baseListTable_1_1_3_left,
      baseListTable_1_1_3_right,
      baseListTable_1_2_0_left,
      baseListTable_1_2_0_right,
      baseListTable_1_2_1_left,
      baseListTable_1_2_1_right,
      baseListTable_1_2_2_left,
      baseListTable_1_2_2_right,
      baseListTable_1_2_3_left,
      baseListTable_1_2_3_right,
      baseListTable_1_3_0_left,
      baseListTable_1_3_0_right,
      baseListTable_1_3_1_left,
      baseListTable_1_3_1_right,
      baseListTable_1_3_2_left,
      baseListTable_1_3_2_right,
      baseListTable_1_3_3_left,
      baseListTable_1_3_3_right,
      baseListTable_2_0_0_left,
      baseListTable_2_0_0_right,
      baseListTable_2_0_1_left,
      baseListTable_2_0_1_right,
      baseListTable_2_0_2_left,
      baseListTable_2_0_2_right,
      baseListTable_2_0_3_left,
      baseListTable_2_0_3_right,
      baseListTable_2_1_0_left,
      baseListTable_2_1_0_right,
      baseListTable_2_1_1_left,
      baseListTable_2_1_1_right,
      baseListTable_2_1_2_left,
      baseListTable_2_1_2_right,
      baseListTable_2_1_3_left,
      baseListTable_2_1_3_right,
      baseListTable_2_2_0_left,
      baseListTable_2_2_0_right,
      baseListTable_2_2_1_left,
      baseListTable_2_2_1_right,
      baseListTable_2_2_2_left,
      baseListTable_2_2_2_right,
      baseListTable_2_2_3_left,
      baseListTable_2_2_3_right,
      baseListTable_2_3_0_left,
      baseListTable_2_3_0_right,
      baseListTable_2_3_1_left,
      baseListTable_2_3_1_right,
      baseListTable_2_3_2_left,
      baseListTable_2_3_2_right,
      baseListTable_2_3_3_left,
      baseListTable_2_3_3_right,
      baseListTable_3_0_0_left,
      baseListTable_3_0_0_right,
      baseListTable_3_0_1_left,
      baseListTable_3_0_1_right,
      baseListTable_3_0_2_left,
      baseListTable_3_0_2_right,
      baseListTable_3_0_3_left,
      baseListTable_3_0_3_right,
      baseListTable_3_1_0_left,
      baseListTable_3_1_0_right,
      baseListTable_3_1_1_left,
      baseListTable_3_1_1_right,
      baseListTable_3_1_2_left,
      baseListTable_3_1_2_right,
      baseListTable_3_1_3_left,
      baseListTable_3_1_3_right,
      baseListTable_3_2_0_left,
      baseListTable_3_2_0_right,
      baseListTable_3_2_1_left,
      baseListTable_3_2_1_right,
      baseListTable_3_2_2_left,
      baseListTable_3_2_2_right,
      baseListTable_3_2_3_left,
      baseListTable_3_2_3_right,
      baseListTable_3_3_0_left,
      baseListTable_3_3_0_right,
      baseListTable_3_3_1_left,
      baseListTable_3_3_1_right,
      baseListTable_3_3_2_left,
      baseListTable_3_3_2_right,
      baseListTable_3_3_3_left,
      baseListTable_3_3_3_right]
end Hadamard668
