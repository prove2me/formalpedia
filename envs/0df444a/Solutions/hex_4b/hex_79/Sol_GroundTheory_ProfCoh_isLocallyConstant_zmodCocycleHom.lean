-- Prove2me | solution 1 for GroundTheory.ProfCoh.isLocallyConstant_zmodCocycleHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:59.540507+00:00
-- url     : https://prove2.me/submissions/78642eac-66d2-41ce-885c-6db57e580414

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein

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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
variable {G n}
namespace GroundTheory.ProfCoh
theorem _root_.solution (z : cocycles (zmodRep.{0} G n) 1) :
    IsLocallyConstant (zmodCocycleHom z) :=
  ((isLocallyConstant_cochainOf (cocycleι _ 1 z)).comp_continuous
    (continuous_pi fun i => by fin_cases i; exact continuous_id)).comp ULift.down
end GroundTheory.ProfCoh
