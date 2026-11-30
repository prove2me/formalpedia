-- Prove2me | solution 1 for Hadamard668.topDistanceList_eq_lookup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:51:33.9409+00:00
-- url     : https://prove2.me/submissions/6c179b4b-bb01-4dea-af5b-8e98b8d12d51

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Theorems.hex_be.hex_69.Thm_Hadamard668_topListTable_0_0_0
import Theorems.hex_66.hex_ef.Thm_Hadamard668_topListTable_0_0_1
import Theorems.hex_c0.hex_b4.Thm_Hadamard668_topListTable_0_0_2
import Theorems.hex_8d.hex_c8.Thm_Hadamard668_topListTable_0_0_3
import Theorems.hex_88.hex_39.Thm_Hadamard668_topListTable_0_1_0
import Theorems.hex_16.hex_52.Thm_Hadamard668_topListTable_0_1_1
import Theorems.hex_e1.hex_21.Thm_Hadamard668_topListTable_0_1_2
import Theorems.hex_88.hex_99.Thm_Hadamard668_topListTable_0_1_3
import Theorems.hex_1c.hex_bc.Thm_Hadamard668_topListTable_0_2_0
import Theorems.hex_bb.hex_af.Thm_Hadamard668_topListTable_0_2_1
import Theorems.hex_37.hex_50.Thm_Hadamard668_topListTable_0_2_2
import Theorems.hex_63.hex_80.Thm_Hadamard668_topListTable_0_2_3
import Theorems.hex_c9.hex_fa.Thm_Hadamard668_topListTable_0_3_0
import Theorems.hex_6b.hex_9b.Thm_Hadamard668_topListTable_0_3_1
import Theorems.hex_d5.hex_de.Thm_Hadamard668_topListTable_0_3_2
import Theorems.hex_77.hex_0d.Thm_Hadamard668_topListTable_0_3_3
import Theorems.hex_61.hex_c5.Thm_Hadamard668_topListTable_1_0_0
import Theorems.hex_76.hex_59.Thm_Hadamard668_topListTable_1_0_1
import Theorems.hex_8f.hex_1f.Thm_Hadamard668_topListTable_1_0_2
import Theorems.hex_9e.hex_cb.Thm_Hadamard668_topListTable_1_0_3
import Theorems.hex_b1.hex_d7.Thm_Hadamard668_topListTable_1_1_0
import Theorems.hex_fc.hex_3a.Thm_Hadamard668_topListTable_1_1_1
import Theorems.hex_18.hex_be.Thm_Hadamard668_topListTable_1_1_2
import Theorems.hex_df.hex_e8.Thm_Hadamard668_topListTable_1_1_3
import Theorems.hex_4e.hex_71.Thm_Hadamard668_topListTable_1_2_0
import Theorems.hex_a1.hex_ff.Thm_Hadamard668_topListTable_1_2_1
import Theorems.hex_8e.hex_ec.Thm_Hadamard668_topListTable_1_2_2
import Theorems.hex_3b.hex_ea.Thm_Hadamard668_topListTable_1_2_3
import Theorems.hex_88.hex_45.Thm_Hadamard668_topListTable_1_3_0
import Theorems.hex_62.hex_4c.Thm_Hadamard668_topListTable_1_3_1
import Theorems.hex_5e.hex_82.Thm_Hadamard668_topListTable_1_3_2
import Theorems.hex_d6.hex_78.Thm_Hadamard668_topListTable_1_3_3
import Theorems.hex_77.hex_a8.Thm_Hadamard668_topListTable_2_0_0
import Theorems.hex_c2.hex_52.Thm_Hadamard668_topListTable_2_0_1
import Theorems.hex_89.hex_5f.Thm_Hadamard668_topListTable_2_0_2
import Theorems.hex_7c.hex_27.Thm_Hadamard668_topListTable_2_0_3
import Theorems.hex_d7.hex_00.Thm_Hadamard668_topListTable_2_1_0
import Theorems.hex_fc.hex_40.Thm_Hadamard668_topListTable_2_1_1
import Theorems.hex_9f.hex_1f.Thm_Hadamard668_topListTable_2_1_2
import Theorems.hex_5e.hex_20.Thm_Hadamard668_topListTable_2_1_3
import Theorems.hex_56.hex_58.Thm_Hadamard668_topListTable_2_2_0
import Theorems.hex_f3.hex_b0.Thm_Hadamard668_topListTable_2_2_1
import Theorems.hex_c6.hex_da.Thm_Hadamard668_topListTable_2_2_2
import Theorems.hex_fc.hex_c7.Thm_Hadamard668_topListTable_2_2_3
import Theorems.hex_90.hex_e5.Thm_Hadamard668_topListTable_2_3_0
import Theorems.hex_f4.hex_b1.Thm_Hadamard668_topListTable_2_3_1
import Theorems.hex_5d.hex_23.Thm_Hadamard668_topListTable_2_3_2
import Theorems.hex_90.hex_b7.Thm_Hadamard668_topListTable_2_3_3
import Theorems.hex_4a.hex_da.Thm_Hadamard668_topListTable_3_0_0
import Theorems.hex_a6.hex_81.Thm_Hadamard668_topListTable_3_0_1
import Theorems.hex_0a.hex_6d.Thm_Hadamard668_topListTable_3_0_2
import Theorems.hex_94.hex_81.Thm_Hadamard668_topListTable_3_0_3
import Theorems.hex_37.hex_75.Thm_Hadamard668_topListTable_3_1_0
import Theorems.hex_91.hex_12.Thm_Hadamard668_topListTable_3_1_1
import Theorems.hex_ef.hex_67.Thm_Hadamard668_topListTable_3_1_2
import Theorems.hex_89.hex_d4.Thm_Hadamard668_topListTable_3_1_3
import Theorems.hex_33.hex_e1.Thm_Hadamard668_topListTable_3_2_0
import Theorems.hex_77.hex_c5.Thm_Hadamard668_topListTable_3_2_1
import Theorems.hex_8a.hex_19.Thm_Hadamard668_topListTable_3_2_2
import Theorems.hex_c5.hex_21.Thm_Hadamard668_topListTable_3_2_3
import Theorems.hex_96.hex_10.Thm_Hadamard668_topListTable_3_3_0
import Theorems.hex_43.hex_21.Thm_Hadamard668_topListTable_3_3_1
import Theorems.hex_1f.hex_f9.Thm_Hadamard668_topListTable_3_3_2
import Theorems.hex_bd.hex_b1.Thm_Hadamard668_topListTable_3_3_3


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t a q k : Nat}
    (ht : t < 4) (ha : a < 4) (hq : q < 4) (hk : k < 166) :
    topDistanceList t a q k = topLookupList t a q k := by
  interval_cases t <;> interval_cases a <;> interval_cases q <;>
    simp [topDistanceList, topLookupList, Nat.mod_eq_of_lt hk,
      topListTable_0_0_0,
      topListTable_0_0_1,
      topListTable_0_0_2,
      topListTable_0_0_3,
      topListTable_0_1_0,
      topListTable_0_1_1,
      topListTable_0_1_2,
      topListTable_0_1_3,
      topListTable_0_2_0,
      topListTable_0_2_1,
      topListTable_0_2_2,
      topListTable_0_2_3,
      topListTable_0_3_0,
      topListTable_0_3_1,
      topListTable_0_3_2,
      topListTable_0_3_3,
      topListTable_1_0_0,
      topListTable_1_0_1,
      topListTable_1_0_2,
      topListTable_1_0_3,
      topListTable_1_1_0,
      topListTable_1_1_1,
      topListTable_1_1_2,
      topListTable_1_1_3,
      topListTable_1_2_0,
      topListTable_1_2_1,
      topListTable_1_2_2,
      topListTable_1_2_3,
      topListTable_1_3_0,
      topListTable_1_3_1,
      topListTable_1_3_2,
      topListTable_1_3_3,
      topListTable_2_0_0,
      topListTable_2_0_1,
      topListTable_2_0_2,
      topListTable_2_0_3,
      topListTable_2_1_0,
      topListTable_2_1_1,
      topListTable_2_1_2,
      topListTable_2_1_3,
      topListTable_2_2_0,
      topListTable_2_2_1,
      topListTable_2_2_2,
      topListTable_2_2_3,
      topListTable_2_3_0,
      topListTable_2_3_1,
      topListTable_2_3_2,
      topListTable_2_3_3,
      topListTable_3_0_0,
      topListTable_3_0_1,
      topListTable_3_0_2,
      topListTable_3_0_3,
      topListTable_3_1_0,
      topListTable_3_1_1,
      topListTable_3_1_2,
      topListTable_3_1_3,
      topListTable_3_2_0,
      topListTable_3_2_1,
      topListTable_3_2_2,
      topListTable_3_2_3,
      topListTable_3_3_0,
      topListTable_3_3_1,
      topListTable_3_3_2,
      topListTable_3_3_3]
end Hadamard668
