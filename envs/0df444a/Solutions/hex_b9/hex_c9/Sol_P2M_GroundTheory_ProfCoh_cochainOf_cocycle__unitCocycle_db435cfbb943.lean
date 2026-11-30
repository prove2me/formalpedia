-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:33:14.093141+00:00
-- url     : https://prove2.me/submissions/50f89ad2-2179-45a4-a76f-61fe995fb757

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    cochainOf _ (cocycleι _ 0 (unitCocycle (k := k) (G := G))) = oneCochain :=
  congrArg (cochainOf _) ((cochainsComplex (𝟙_ (Rep.{u} k G))).i_cyclesMk _ _ _ _)
end GroundTheory.ProfCoh
