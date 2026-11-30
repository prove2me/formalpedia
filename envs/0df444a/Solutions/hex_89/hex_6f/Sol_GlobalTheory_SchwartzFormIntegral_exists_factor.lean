-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:04.942045+00:00
-- url     : https://prove2.me/submissions/5e2e7607-d14a-4e48-acbe-117dbf352bae

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution {E B : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup B]
    [NormedSpace ℂ B] (ι : E →ₗ[ℂ] B) (hι : Function.Injective ι) (T : E →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ φ, ‖T φ‖ ≤ C * ‖ι φ‖) : ∃ T' : B →L[ℂ] ℂ, ∀ φ, T' (ι φ) = T φ := by
  let e := LinearEquiv.ofInjective ι hι
  have he : ∀ y : LinearMap.range ι, ι (e.symm y) = y := fun y => by
    have : ((e (e.symm y) : LinearMap.range ι) : B) = ι (e.symm y) := rfl
    rw [← this, e.apply_symm_apply]
  let g : LinearMap.range ι →L[ℂ] ℂ := (T ∘ₗ e.symm.toLinearMap).mkContinuous C (fun y => by
    have := h (e.symm y)
    rw [he] at this
    exact this)
  obtain ⟨T', hT', -⟩ := exists_extension_norm_eq (LinearMap.range ι) g
  refine ⟨T', fun φ => ?_⟩
  have := hT' (e φ)
  refine this.trans ?_
  change T (e.symm (e φ)) = T φ
  rw [e.symm_apply_apply]
end GlobalTheory.SchwartzFormIntegral
