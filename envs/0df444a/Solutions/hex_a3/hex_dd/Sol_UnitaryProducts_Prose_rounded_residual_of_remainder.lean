-- Prove2me | solution 1 for UnitaryProducts.Prose.rounded_residual_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:39.402854+00:00
-- url     : https://prove2.me/submissions/01a6e150-77c5-47d1-a51c-ee862f766f0d

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Theorems.hex_6f.hex_6b.Thm_UnitaryProducts_Prose_local_residual_five_terms_of_remainder

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (K K₀ G D Y Yd J : 𝕄) (τ : ℝ)
    (hrem : K - K₀ - τ • D = J)
    (hode : Yd + I • (G * Y - Y * G) = τ • D) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      J - I • ((K - G) * Y) + I • (Y * (K₀ - G)) := by
  rw [local_residual_five_terms_of_remainder K K₀ D Y Yd J τ hrem]
  have hYd : Yd = τ • D - I • (G * Y - Y * G) := by
    rw [← hode]
    abel
  rw [hYd]
  simp only [smul_sub, sub_mul, mul_sub]
  abel
end UnitaryProducts.Prose
