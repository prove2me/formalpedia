-- Prove2me | solution 1 for GroundTheory.ProfCoh.isLocallyConstant_cochain_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:02:53.050515+00:00
-- url     : https://prove2.me/submissions/5c2ee599-50d1-4e38-a9a8-b51358a2acd2

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne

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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
omit [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (w : (Fin 0 → G) → A) : IsLocallyConstant w := by
  have h : w = fun _ => w Fin.elim0 := funext fun x => congrArg w (Subsingleton.elim _ _)
  rw [h]
  exact IsLocallyConstant.const _
end GroundTheory.ProfCoh
