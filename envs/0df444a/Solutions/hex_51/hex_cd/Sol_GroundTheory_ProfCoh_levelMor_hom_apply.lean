-- Prove2me | solution 1 for GroundTheory.ProfCoh.levelMor_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:54:41.219616+00:00
-- url     : https://prove2.me/submissions/9694edf4-9f05-4f6d-8597-3699d29eb7c2

import Mathlib
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure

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
variable (K : FiniteSubfield)
variable {K}
variable {F : FiniteSubfield} [Fact (K ≤ F)]
namespace GroundTheory.ProfCoh
theorem _root_.solution [F.1.fixingSubgroup.Normal] (x : Additive (IdeleGroup F.1)) :
    (levelMor K F).hom x = Additive.ofMul (of F x.toMul) :=
  rfl
end GroundTheory.ProfCoh
