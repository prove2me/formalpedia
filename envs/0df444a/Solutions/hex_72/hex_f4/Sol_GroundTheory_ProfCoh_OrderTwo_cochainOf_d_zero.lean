-- Prove2me | solution 1 for GroundTheory.ProfCoh.OrderTwo.cochainOf_d_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:14.040299+00:00
-- url     : https://prove2.me/submissions/09fa9dc7-2b0b-4eaa-8c01-eb9d959e12af

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
import Theorems.hex_3b.hex_88.Thm_GroundTheory_ProfCoh_OrderTwo_d_zero_apply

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
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (w : (cochainsComplex A).X 0) (g : G) :
    cochainOf A (((cochainsComplex A).d 0 1).hom w) ![g] =
      A.ρ g (cochainOf A w Fin.elim0) - cochainOf A w Fin.elim0 :=
  (congrFun (cochainOf_d (A := A) w) ![g]).trans (d_zero_apply A _ g)
end GroundTheory.ProfCoh.OrderTwo
