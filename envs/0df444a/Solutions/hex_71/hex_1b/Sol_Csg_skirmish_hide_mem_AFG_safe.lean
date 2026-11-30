-- Prove2me | solution 1 for Csg.skirmish_hide_mem_AFG_safe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:44:41.944411+00:00
-- url     : https://prove2.me/submissions/502bf236-e973-412b-abe7-95455b8aeb4b

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_6c.hex_f1.Thm_Csg_skirmish_safe_le_AFGX_safe_safe

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    SkirmishPos.hide ∈ skirmishCSG.AFG skirmishSafe :=
  (skirmishCSG.AFGOuter skirmishSafe).le_gfp skirmish_safe_le_AFGX_safe_safe (by decide)
end Csg
