-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.toClassLimit_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:12.390902+00:00
-- url     : https://prove2.me/submissions/30cfcda1-638a-4a46-9fe9-a629377b5cf5

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield
namespace GroundTheory.ProfCoh.IdeleLimit
theorem _root_.solution : Function.Surjective toClassLimit := by
  intro c
  obtain ⟨F, c, rfl⟩ := IdeleClassLimit.exists_of c
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective F.1 c
  exact ⟨of F x, rfl⟩
end GroundTheory.ProfCoh.IdeleLimit
