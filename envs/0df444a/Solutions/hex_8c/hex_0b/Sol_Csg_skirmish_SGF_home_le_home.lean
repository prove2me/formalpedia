-- Prove2me | solution 1 for Csg.skirmish_SGF_home_le_home
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:20:30.747031+00:00
-- url     : https://prove2.me/submissions/62fc7721-c683-4008-8d82-66973139b221

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_92.hex_27.Thm_OrderHom_gfp_le_map_map_top
import Theorems.hex_9c.hex_3b.Thm_Csg_skirmish_SGFOuter_top_le_safe
import Theorems.hex_67.hex_a6.Thm_Csg_skirmish_SGFOuter_safe_le_home

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.SGF ({SkirmishPos.home} : Set SkirmishPos)
      ≤ ({SkirmishPos.home} : Set SkirmishPos) := by
  have hstep : skirmishCSG.SGFOuter ({SkirmishPos.home} : Set SkirmishPos)
      (skirmishCSG.SGFOuter ({SkirmishPos.home} : Set SkirmishPos) ⊤)
      ≤ ({SkirmishPos.home} : Set SkirmishPos) :=
    ((skirmishCSG.SGFOuter ({SkirmishPos.home} : Set SkirmishPos)).mono
      skirmish_SGFOuter_top_le_safe).trans skirmish_SGFOuter_safe_le_home
  exact (OrderHom.gfp_le_map_map_top
      (skirmishCSG.SGFOuter ({SkirmishPos.home} : Set SkirmishPos))).trans hstep
end Csg
