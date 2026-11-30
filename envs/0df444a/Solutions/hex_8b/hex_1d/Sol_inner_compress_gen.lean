-- Prove2me | solution 1 for inner_compress_gen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:00:25.69643+00:00
-- url     : https://prove2.me/submissions/a7450fc0-f648-4088-b83f-e30d097cd7a8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [CompleteSpace E] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (A : E →L[ℂ] E) (x y : F) :
    ⟪x, (π ∘L A ∘L ι) y⟫_ℂ = ⟪ι x, A (ι y)⟫_ℂ := by
  rw [hadj]; rfl
