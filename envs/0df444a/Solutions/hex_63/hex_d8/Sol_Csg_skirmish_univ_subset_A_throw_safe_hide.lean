-- Prove2me | solution 1 for Csg.skirmish_univ_subset_A_throw_safe_hide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:11:22.727185+00:00
-- url     : https://prove2.me/submissions/6eab809a-b85b-4088-88e5-31baf3285fc1

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_6a.hex_33.Thm_Csg_skirmishK_support_hide_hide_wait
import Theorems.hex_15.hex_9b.Thm_Csg_skirmishK_support_hide_run_wait


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    (Set.univ : Set SoldierMove) ⊆
      skirmishCSG.A ({SniperMove.throw} : Set SniperMove) skirmishSafe SkirmishPos.hide := by
  intro a1 _
  cases a1 with
  | hide =>
      intro a2
      cases a2 with
      | throw => left; rfl
      | wait =>
          right
          rw [skirmishK_support_hide_hide_wait]
          exact Set.singleton_subset_iff.mpr (by decide)
  | run =>
      intro a2
      cases a2 with
      | throw => left; rfl
      | wait =>
          right
          rw [skirmishK_support_hide_run_wait]
          exact Set.singleton_subset_iff.mpr (by decide)
end Csg
