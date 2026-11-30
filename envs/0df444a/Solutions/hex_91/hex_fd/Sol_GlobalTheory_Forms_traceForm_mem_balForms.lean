-- Prove2me | solution 1 for GlobalTheory.Forms.traceForm_mem_balForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:18.469999+00:00
-- url     : https://prove2.me/submissions/40fe4874-7a61-4e95-a2be-a82b5cf317aa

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
namespace GlobalTheory.Forms
theorem _root_.solution {t : O →ₗ[ℤ] A} (ht : ∀ x, t (star x) = t x) :
    traceForm t ∈ balForms S O O A :=
  ⟨fun x y => by rw [traceForm_apply, traceForm_apply, ← ht, star_mul, star_star],
    fun a x y => by
      rw [traceForm_apply, traceForm_apply, smul_eq_mul, smul_eq_mul, star_mul, star_star]
      congr 1
      ring⟩
end GlobalTheory.Forms
