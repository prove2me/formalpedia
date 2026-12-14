-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_charKer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:22.574926+00:00
-- url     : https://prove2.me/submissions/de874fe4-f5fc-461c-b1e9-2420e0be33b9

import Mathlib
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_8a.hex_f9.Def_GroundTheory_ProfiniteCohomology_CyclicCupInflation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
variable {G : Type} [Group G]
theorem solution {χ : Additive G →+ AddCircle (1 : ℚ)} {x : G} :
    x ∈ charKer χ ↔ χ (Additive.ofMul x) = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
