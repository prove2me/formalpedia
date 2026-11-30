-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_addMonoidHom_zmod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:18:47.543219+00:00
-- url     : https://prove2.me/submissions/9e1f5d9c-293e-4088-a090-504cad5b5d97

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion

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
open Function
variable {n : ℕ}
variable [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A : Type*} [AddCommGroup A] [Finite A] :
    Nat.card (A →+ ZMod n) ≤ Nat.card A :=
  (Nat.card_le_card_of_injective _ comp_zmodToQZ_injective).trans QZ.card_hom_le
end GroundTheory.ProfCoh
