-- Prove2me | solution 1 for Comp.HideOrRun.hr_answers_AF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:35:06.304926+00:00
-- url     : https://prove2.me/submissions/e3884832-5795-4bac-9380-6a16233a9d36

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Definitions.hex_6b.hex_4f.Def_Comp_HideOrRunQ
import Theorems.hex_69.hex_b3.Thm_Comp_HideOrRun_hr_AF

set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Csg
open Comp.HideOrRun
namespace Comp.HideOrRun
theorem _root_.solution :
    game.Answers game_wf (Objective.almostReach target) (Answer.region target) :=
  .almostReach hr_AF
end Comp.HideOrRun
