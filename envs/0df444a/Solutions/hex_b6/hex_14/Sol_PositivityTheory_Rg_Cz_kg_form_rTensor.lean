-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kg_form_rTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:52.265757+00:00
-- url     : https://prove2.me/submissions/47cccba8-2112-4fc8-8e1b-ab2d3a1459af

import Mathlib
import Definitions.hex_ce.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgFormRTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (B : (V ⊗[ℂ] (Fin d → ℂ)) →ₗ[ℂ] (V ⊗[ℂ] (Fin d → ℂ)) →ₗ⋆[ℂ] ℂ)
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (hB : ∀ φ ψ v w, B (φ ⊗ₜ v) (ψ ⊗ₜ w) = H ψ φ * (star w ⬝ᵥ v))
    (A : V →ₗ[ℂ] V) (s : ℂ) (hA : ∀ φ ψ, H (A φ) ψ + H φ (A ψ) = s * H φ ψ) (x y : V ⊗[ℂ] (Fin d → ℂ)) :
    B (A.rTensor _ x) y + B x (A.rTensor _ y) = s * B x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply]; linear_combination hx + hx'
  | tmul φ v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add]; linear_combination hy + hy'
    | tmul ψ w =>
      simp only [LinearMap.rTensor_tmul, hB]
      linear_combination (star w ⬝ᵥ v) * hA ψ φ
end PositivityTheory.Rg.Cz
