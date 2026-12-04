-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:15.446843+00:00
-- url     : https://prove2.me/submissions/ef65104b-e73b-46e6-a2c0-bdc9255cb9fa

import Mathlib
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Theorems.hex_55.hex_43.Thm_GroundTheory_ProfCoh_cohomologyMap_inflation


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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenNormalSubgroup G) {A A' : Rep.{u} k G}
    [IsDiscreteRep A] [IsDiscreteRep A'] (f : A ⟶ A') {n : ℕ}
    (x : groupCohomology (A.quotientToInvariants (U : Subgroup G)) n) :
    cohomologyMap f n (inflation A U n x) =
      inflation A' U n (groupCohomology.map (MonoidHom.id _) (invariantsMap (U : Subgroup G) f) n x) :=
  cohomologyMap_inflation U f x
end GroundTheory.ProfCoh
