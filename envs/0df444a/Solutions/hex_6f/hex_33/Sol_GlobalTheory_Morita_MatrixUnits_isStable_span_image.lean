-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.isStable_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:50.758823+00:00
-- url     : https://prove2.me/submissions/84284f03-8f94-43aa-ad23-e3c0ea60656e

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
variable {σ : R →+* R} (F : N →ₛₗ[σ] N)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) {L : Submodule R N} (hL : U.IsStable L) :
    U.IsStable (Submodule.span R (F '' L)) := by
  intro i j
  have : Submodule.span R (F '' L) ≤ (Submodule.span R (F '' L)).comap (U.E i j) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [← hF]
    exact Submodule.subset_span ⟨_, hL i j x hx, rfl⟩
  exact fun x hx => this hx
end GlobalTheory.Morita.MatrixUnits
