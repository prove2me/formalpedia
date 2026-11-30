-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_iCycles_eq_of_d_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:21:22.157054+00:00
-- url     : https://prove2.me/submissions/bbe08530-79a2-4c16-ae82-9bdf8c2e2698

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
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0) :
    ∃ z : K.cycles n, (K.iCycles n).hom z = x := by
  refine exists_iCycles_eq K x ?_
  rw [CochainComplex.next]
  exact hx
end GroundTheory.ProfCoh
