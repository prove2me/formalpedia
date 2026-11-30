-- Prove2me | solution 1 for Csg.skirmish_A_safe_home_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:08:36.887432+00:00
-- url     : https://prove2.me/submissions/3f1e256d-bedc-4420-b36e-f50b0ff03d02

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_66.hex_19.Thm_Csg_skirmishK_support_home


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.A (∅ : Set SniperMove) skirmishSafe SkirmishPos.home = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a1 a2
  right
  rw [skirmishK_support_home]
  exact Set.singleton_subset_iff.mpr (by decide)
end Csg
