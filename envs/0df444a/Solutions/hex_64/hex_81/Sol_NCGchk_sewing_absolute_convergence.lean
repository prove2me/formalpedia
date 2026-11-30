-- Prove2me | solution 1 for NCGchk.sewing_absolute_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:26:03.072048+00:00
-- url     : https://prove2.me/submissions/15fdd8fc-3164-4913-b56d-80b694c96575

import Mathlib
import Theorems.hex_ed.hex_a0.Thm_NullConeGravity_sewing_absolute_convergence
namespace NCGchk
theorem _root_.solution
    {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : ι → E) (he : Orthonormal ℂ e)
    (htotal : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (U₁ U₂ : E ≃ₗᵢ[ℂ] E) (φ ψ : E) :
    Summable (fun i : ι => ‖inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)‖) ∧
    (∑' i : ι, inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)) = inner ℂ φ (U₂ (U₁ ψ)) ∧
    (∑' i : ι, ‖inner ℂ φ (U₂ (e i)) * inner ℂ (e i) (U₁ ψ)‖) ≤ ‖φ‖ * ‖ψ‖ := by
  exact NullConeGravity.sewing_absolute_convergence e he htotal U₁ U₂ φ ψ
end NCGchk
