-- Prove2me | solution 2 for GlobalTheory.Forms.mem_symForms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:18.045874+00:00
-- url     : https://prove2.me/submissions/a633c681-a009-4890-86d8-3fd2d52493e3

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
variable (S : Type*) [Semiring S] (Y : Type*) [AddCommGroup Y] (A : Type*) [AddCommGroup A]
  [Module S A]
variable {S Y A}
theorem solution {b : Bil Y A} : b ∈ symForms S Y A ↔ ∀ y y', b y y' = b y' y := by 
  exact Iff.rfl
