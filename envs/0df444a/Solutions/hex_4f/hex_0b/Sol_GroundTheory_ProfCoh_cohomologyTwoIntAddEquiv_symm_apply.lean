-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyTwoIntAddEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:05.498627+00:00
-- url     : https://prove2.me/submissions/823a4108-8f88-47c9-9f70-1bf32d7f7506

import Mathlib
import Definitions.hex_eb.hex_37.Def_GroundTheory_ProfiniteCohomology_CharactersDefs
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_a8.hex_51.Def_GroundTheory_TateCohomology_Characters
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters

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
open CategoryTheory Limits MonoidalCategory groupCohomology
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (χ : Additive G →ₜ+ QZ) :
    (cohomologyTwoIntAddEquiv G).symm χ =
      (δ (GroundTheory.GroupCoh.ratSES_shortExact G) 1 2 rfl).hom
        ((cohomologyOneRatModIntIso G).inv.hom χ) :=
  rfl
end GroundTheory.ProfCoh
