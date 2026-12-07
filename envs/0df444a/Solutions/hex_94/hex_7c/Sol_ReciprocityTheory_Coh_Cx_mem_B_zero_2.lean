-- Prove2me | solution 2 for ReciprocityTheory.Coh.Cx.mem_B_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:21.977262+00:00
-- url     : https://prove2.me/submissions/449ea4ea-aafe-4518-a609-2ff69b3971fe

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
universe u
open ReciprocityTheory.Coh.Cx
variable {R : Type u} [CommRing R] {A B C : Cx R}
theorem solution {x : A.X 0} : x ∈ A.B 0 ↔ x = 0 := by 
  exact Iff.rfl
