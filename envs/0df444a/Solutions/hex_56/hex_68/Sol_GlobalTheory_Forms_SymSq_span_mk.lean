-- Prove2me | solution 1 for GlobalTheory.Forms.SymSq.span_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:08:57.56491+00:00
-- url     : https://prove2.me/submissions/5573a403-5b9d-4d17-ac8e-3d7048296f32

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
variable {S : Type*} [Semiring S] (Y : Type*) [AddCommGroup Y]
open GlobalTheory.Forms.SymSq
variable {Y}
namespace GlobalTheory.Forms.SymSq
theorem _root_.solution : Submodule.span ℤ {x : SymSq Y | ∃ y y', x = mk y y'} = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span ℤ _), LinearMap.ker_eq_top]
  ext y y'
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨y, y', rfl⟩)
end GlobalTheory.Forms.SymSq
