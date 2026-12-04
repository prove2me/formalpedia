-- Prove2me | solution 1 for GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:20:23.744275+00:00
-- url     : https://prove2.me/submissions/c3d11be1-1656-47a6-8abf-69218da1380a

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction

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
open GroundTheory GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
variable {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks]
namespace GroundTheory.Brauer
theorem _root_.solution (E : IntermediateField K Ks) (x : Additive Ksˣ) :
    (galUnitsRestrictScalars E).hom x = x :=
  rfl
end GroundTheory.Brauer
