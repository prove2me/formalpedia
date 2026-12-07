-- Prove2me | solution 2 for ReciprocityTheory.Coh.Cx.Hom.id_H
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:55.894335+00:00
-- url     : https://prove2.me/submissions/d332826f-9384-4b11-a0e5-364bc72fde98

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
theorem solution (n : ℕ) : (Hom.id A).H n = LinearMap.id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
