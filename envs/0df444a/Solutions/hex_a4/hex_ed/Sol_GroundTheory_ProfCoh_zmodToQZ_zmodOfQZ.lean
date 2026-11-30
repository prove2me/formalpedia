-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodToQZ_zmodOfQZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:26.097707+00:00
-- url     : https://prove2.me/submissions/29c8cf60-5e7c-4710-a047-db487b06eef0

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
variable {A : Type*} [AddCommGroup A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A →+ QZ) (hf : ∀ a, n • f a = 0) (a : A) :
    zmodToQZ n (zmodOfQZ f hf a) = f a :=
  Classical.choose_spec (exists_zmodToQZ_eq (hf a))
end GroundTheory.ProfCoh
