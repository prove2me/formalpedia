-- Prove2me | solution 1 for GroundTheory.ProfCoh.nsmul_coind_zmodRep_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:37.088094+00:00
-- url     : https://prove2.me/submissions/5d06531c-dc6e-4cce-8caf-7b26f0cf5d0f

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced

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
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable [CompactSpace Γ] {n : ℕ} [NeZero n]
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution (W : OpenSubgroup Γ)
    (f : Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n)) : n • f = 0 :=
  Subtype.ext (funext fun x => nsmul_zmodRep_eq_zero (W : Subgroup Γ) n (f.1 x))
end GroundTheory.ProfCoh
