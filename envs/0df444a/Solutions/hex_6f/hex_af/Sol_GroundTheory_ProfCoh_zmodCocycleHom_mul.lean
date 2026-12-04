-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodCocycleHom_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:02.352739+00:00
-- url     : https://prove2.me/submissions/4584523f-4d20-4d05-bd8c-65f8622ab6c4

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Theorems.hex_d7.hex_7a.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__one_mul_of_trivial_da414bab3ec5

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
theorem _root_.solution (z : cocycles (zmodRep.{0} G n) 1) (g h : G) :
    zmodCocycleHom z (g * h) = zmodCocycleHom z g + zmodCocycleHom z h :=
  congrArg ULift.down
    (cochainOf_cocycleι_one_mul_of_trivial (zmodRep.{0} G n) (fun _ _ => rfl) z g h)
end GroundTheory.ProfCoh
