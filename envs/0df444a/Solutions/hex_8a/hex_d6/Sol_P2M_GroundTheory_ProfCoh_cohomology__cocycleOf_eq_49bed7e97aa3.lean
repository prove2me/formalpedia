-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:27.669174+00:00
-- url     : https://prove2.me/submissions/2d2724cc-10b2-42f2-af99-ac5e45ac83a5

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_dd.hex_0d.Thm_GroundTheory_ProfCoh_iCycles_cocycleOf
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267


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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (v v' : locallyConstantCochains B (n + 1))
    (hv : ((cochainsComplex B).d (n + 1) (n + 1 + 1)).hom v = 0)
    (hv' : ((cochainsComplex B).d (n + 1) (n + 1 + 1)).hom v' = 0)
    (w : locallyConstantCochains B n) (hw : ((cochainsComplex B).d n (n + 1)).hom w = v' - v) :
    (cohomologyπ B (n + 1)).hom (cocycleOf (n + 1) v' hv') =
      (cohomologyπ B (n + 1)).hom (cocycleOf (n + 1) v hv) := by
  rw [← sub_eq_zero, ← map_sub]
  refine (homologyπ_succ_eq_zero_iff _ n _).2 ⟨w, ?_⟩
  rw [map_sub, iCycles_cocycleOf, iCycles_cocycleOf]
  exact hw
end GroundTheory.ProfCoh
