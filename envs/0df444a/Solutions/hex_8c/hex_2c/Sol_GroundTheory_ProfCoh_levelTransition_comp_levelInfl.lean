-- Prove2me | solution 1 for GroundTheory.ProfCoh.levelTransition_comp_levelInfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:06:50.59597+00:00
-- url     : https://prove2.me/submissions/b6cd1020-5d3a-441f-a7b2-195443f7a76a

import Mathlib
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Theorems.hex_59.hex_2b.Thm_GroundTheory_ProfCoh_levelCochains_comp
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield}
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    levelTransition K F E n ≫ levelInfl K E n = levelInfl K F n := by
  rw [levelTransition, levelInfl, levelInfl]
  unfold cohomologyMapAlong
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [levelCochains_comp]
end GroundTheory.ProfCoh
