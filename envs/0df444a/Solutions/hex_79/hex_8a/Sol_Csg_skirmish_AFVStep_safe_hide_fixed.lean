-- Prove2me | solution 1 for Csg.skirmish_AFVStep_safe_hide_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:15:16.425254+00:00
-- url     : https://prove2.me/submissions/d1aae3b8-f545-4b45-ad17-202de4cdf4c5

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_20.hex_65.Thm_Csg_skirmish_A_safe_hide_eq_singleton_hide
import Theorems.hex_1b.hex_9f.Thm_Csg_skirmish_B_singleton_hide_safe_hide_eq_univ
import Theorems.hex_22.hex_6c.Thm_Csg_CSG_A_univ_v2


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.AFVStep skirmishSafe skirmishSafe skirmishSafe SkirmishPos.hide
        ({SoldierMove.hide} : Set SoldierMove)
      = ({SoldierMove.hide} : Set SoldierMove) := by
  change skirmishCSG.A (∅ : Set SniperMove) skirmishSafe SkirmishPos.hide ∩
      skirmishCSG.A
        (skirmishCSG.B ({SoldierMove.hide} : Set SoldierMove) skirmishSafe SkirmishPos.hide)
        skirmishSafe SkirmishPos.hide
    = ({SoldierMove.hide} : Set SoldierMove)
  rw [skirmish_B_singleton_hide_safe_hide_eq_univ, skirmishCSG.A_univ_v2,
    skirmish_A_safe_hide_eq_singleton_hide, Set.inter_univ]
end Csg
