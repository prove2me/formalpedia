-- Prove2me | solution 2 for ReciprocityTheory.Coh.TorsionRankLength.mem_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:51.450591+00:00
-- url     : https://prove2.me/submissions/704a4605-9f76-4585-9a43-ea74dfa7aafa

import Mathlib
import Definitions.hex_bc.hex_73.Def_ReciprocityTheory_GroupCohomology_RankLenA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh ReciprocityTheory.Coh.TorsionRankLength
universe u
open Module Submodule Function
open scoped Pointwise TensorProduct
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
theorem solution {r : R} {x : M} : x ∈ K M r ↔ r • x = 0 := by 
  exact Iff.rfl
