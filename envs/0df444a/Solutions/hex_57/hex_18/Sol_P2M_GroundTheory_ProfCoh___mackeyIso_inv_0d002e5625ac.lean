-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___mackeyIso_inv_0d002e5625ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:26.677487+00:00
-- url     : https://prove2.me/submissions/0299d4ce-7562-48fe-82b5-d0774a581a58

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula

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
open CategoryTheory Limits
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)
variable [Fintype (MackeyDoubleCoset U ι)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (d : MackeyDoubleCoset U ι) :
    biproduct.ι (fun d : MackeyDoubleCoset U ι => mackeySummand U ι N d.out) d ≫ (mackeyIso U ι N).inv =
      mackeyIncl U ι N d := by
  rw [mackeyIso, biproduct.uniqueUpToIso_inv]
  exact biproduct.ι_desc _ _
end GroundTheory.ProfCoh
