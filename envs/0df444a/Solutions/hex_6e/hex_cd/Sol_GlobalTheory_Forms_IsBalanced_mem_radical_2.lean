-- Prove2me | solution 2 for GlobalTheory.Forms.IsBalanced.mem_radical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:26.659866+00:00
-- url     : https://prove2.me/submissions/fd7a7d61-96ca-47e2-beef-78b63e135b0d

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
theorem solution {b : Bil Y A} (hb : IsBalanced O b) {y : Y} :
    y ∈ hb.radical ↔ b y = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
