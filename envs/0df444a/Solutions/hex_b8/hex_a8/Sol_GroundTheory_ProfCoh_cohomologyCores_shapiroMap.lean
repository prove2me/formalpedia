-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCores_shapiroMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:34.5157+00:00
-- url     : https://prove2.me/submissions/76608f84-0468-4245-8e2b-1ad95bee6260

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Theorems.hex_5d.hex_fc.Thm_GroundTheory_ProfCoh_inv_shapiroMap_apply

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
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) {A B : Rep.{u} k G} [IsDiscreteRep A]
  [IsDiscreteRep B] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A]
    (w : cohomology (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)) p) :
    cohomologyCores U A p (shapiroMap U (Rep.res (U : Subgroup G).subtype A) p w) =
      cohomologyMap (coindTrace (U : Subgroup G) A) p w := by
  rw [cohomologyCores, ConcreteCategory.comp_apply, inv_shapiroMap_apply]
end GroundTheory.ProfCoh
