-- Prove2me | solution 1 for GroundTheory.ProfCoh.fixingOpenSubgroup_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:30.49002+00:00
-- url     : https://prove2.me/submissions/fc51e21a-15b9-4168-ab01-57f31a152eda

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
namespace GroundTheory.ProfCoh
theorem _root_.solution (M : Rep.{u} k Γ) [IsDiscreteRep M] [Finite M] {w : Γ}
    (hw : w ∈ fixingOpenSubgroup M) (m : M) : M.ρ w m = m := by
  have : w ∈ ⨅ m : M, stabilizer M.ρ m := hw
  rw [Subgroup.mem_iInf] at this
  exact this m
end GroundTheory.ProfCoh
