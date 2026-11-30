-- Prove2me | solution 1 for Csg.skirmish_safe_subset_AFpre1_empty_safe_safe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:22:03.667395+00:00
-- url     : https://prove2.me/submissions/b27c906e-99c6-4f68-a0ff-9cccadc7e533

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_b6.hex_cf.Thm_Csg_skirmish_hide_mem_AFpre1_empty_safe_safe
import Theorems.hex_f1.hex_d4.Thm_Csg_skirmish_home_mem_AFpre1_empty_safe_safe

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishSafe ⊆ skirmishCSG.AFpre1 (∅ : Set SkirmishPos) skirmishSafe skirmishSafe := by
  intro s hs
  cases s with
  | hide => exact skirmish_hide_mem_AFpre1_empty_safe_safe
  | home => exact skirmish_home_mem_AFpre1_empty_safe_safe
  | wet => exact absurd hs (by decide)
end Csg
