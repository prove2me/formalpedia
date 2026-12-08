-- Prove2me | solution 3 for ReciprocityTheory.Gal.mem_contMaps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:29.43238+00:00
-- url     : https://prove2.me/submissions/5c8cc801-3482-4ec0-b670-eb59282cb0cb

import Mathlib
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Gal
set_option linter.unusedVariables false
noncomputable section
open Representation
variable {R : Type*} [CommRing R]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable (R M)
variable {R M}
theorem solution {X : Type*} [TopologicalSpace X] (f : X → M) :
    f ∈ contMaps R M X ↔ Continuous f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold contMaps; first | fun_prop | continuity | measurability | simp_all | aesop)
