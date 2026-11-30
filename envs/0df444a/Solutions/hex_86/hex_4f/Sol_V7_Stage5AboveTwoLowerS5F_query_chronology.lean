-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.query_chronology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:02:35.116489+00:00
-- url     : https://prove2.me/submissions/3d5e6846-454e-4d5a-9a53-f11f2f443c24

import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Theorems.hex_05.hex_0f.Thm_V7_Stage5AboveTwoLowerS5F_obsPrefix_eq_map_range

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) (t : ℕ) :
    query P t = if t = 0 then 0 else
      P.algorithm.nextQuery 0
        ((List.range t).map
          (fun s => (partialOracle P s).observe (query P s))) := by
  rw [query, stepQuery, obsPrefix_eq_map_range]
end V7.Stage5AboveTwoLowerS5F
