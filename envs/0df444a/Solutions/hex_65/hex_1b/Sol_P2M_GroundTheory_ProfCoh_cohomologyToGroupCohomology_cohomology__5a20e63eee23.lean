-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyToGroupCohomology_cohomology__5a20e63eee23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:34:39.483019+00:00
-- url     : https://prove2.me/submissions/7120a802-aee7-448c-a0f9-11250e09d1b7

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology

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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : cocycles A p) :
    cohomologyToGroupCohomology A p (cohomologyπ A p x) =
      groupCohomology.π A p (HomologicalComplex.cyclesMap (cochainsComplexι A) p x) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (cochainsComplexι A) p) x
end GroundTheory.ProfCoh
