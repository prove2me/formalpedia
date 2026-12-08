-- Prove2me | solution 3 for ReciprocityTheory.Coh.TorsionRankLength.mem_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:09.398483+00:00
-- url     : https://prove2.me/submissions/08a0c264-5b3e-4f92-927e-afbe25d5de09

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
