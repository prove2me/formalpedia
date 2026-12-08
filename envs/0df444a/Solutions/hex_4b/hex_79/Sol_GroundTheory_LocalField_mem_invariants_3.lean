-- Prove2me | solution 3 for GroundTheory.LocalField.mem_invariants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:27.432581+00:00
-- url     : https://prove2.me/submissions/f15ab955-5812-4d82-a7ca-7fdbd6e6ed58

import Mathlib
import Definitions.hex_03.hex_c1.Def_GroundTheory_LocalFields_FilteredSurj
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Finset Filter
variable (G M : Type*) [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
omit [Fintype G]
theorem solution {x : M} : x ∈ invariants G M ↔ ∀ g : G, g • x = x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
