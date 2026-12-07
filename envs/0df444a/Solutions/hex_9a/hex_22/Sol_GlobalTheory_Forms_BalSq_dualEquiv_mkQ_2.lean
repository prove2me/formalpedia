-- Prove2me | solution 2 for GlobalTheory.Forms.BalSq.dualEquiv_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:27:54.270202+00:00
-- url     : https://prove2.me/submissions/bfcd1580-bc7a-4603-89d9-b88f6844fc12

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]
open GlobalTheory.Forms.BalSq
theorem solution [Module.Finite ℤ Y] [Module.Free ℤ Y] (x : SymSq Y) :
    dualEquiv O Y ((balRel O Y).mkQ x) = (balInclusion O Y).dualMap (SymSq.dualEquiv Y x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
