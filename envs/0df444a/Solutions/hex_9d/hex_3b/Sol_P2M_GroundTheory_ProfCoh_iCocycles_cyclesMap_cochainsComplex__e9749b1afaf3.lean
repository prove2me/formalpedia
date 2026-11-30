-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_iCocycles_cyclesMap_cochainsComplex__e9749b1afaf3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:42.963636+00:00
-- url     : https://prove2.me/submissions/92323705-ba80-446c-9544-64f03cbaa47a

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
    groupCohomology.iCocycles A p (HomologicalComplex.cyclesMap (cochainsComplexι A) p x) =
      cochainOf A (cocycleι A p x) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsComplexι A) p) x
end GroundTheory.ProfCoh
