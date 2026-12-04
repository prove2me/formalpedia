-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_groupCohomology_two_ideleClassRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:44.226766+00:00
-- url     : https://prove2.me/submissions/35a93b4e-4272-417f-94f2-263b6a67e1f4

import Mathlib
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Definitions.hex_68.hex_0f.Def_GroundTheory_TateCohomology_TateResEqZeroOfNsmulEqZero
import Definitions.hex_57.hex_4e.Def_GroundTheory_TateCohomology_ResCoresPos
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_37.hex_03.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_NatCardGroupCohomologyTwoIdeleClassRepDvd
import Theorems.hex_c7.hex_9b.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_dvd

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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Finite (groupCohomology (ideleClassRep K L) 2) :=
  Nat.finite_of_card_ne_zero fun h =>
    Module.finrank_pos.ne' (Nat.eq_zero_of_zero_dvd (h ▸ natCard_groupCohomology_two_ideleClassRep_dvd))
end GroundTheory.ProfCoh
