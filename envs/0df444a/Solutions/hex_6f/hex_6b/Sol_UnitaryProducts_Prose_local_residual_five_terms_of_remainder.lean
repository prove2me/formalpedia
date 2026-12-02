-- Prove2me | solution 1 for UnitaryProducts.Prose.local_residual_five_terms_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:01.841098+00:00
-- url     : https://prove2.me/submissions/6cd145d7-5e3c-4768-8171-9f6b8075fbe4

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Theorems.hex_df.hex_7f.Thm_UnitaryProducts_Prose_local_residual_at_sample

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (K K₀ D Y Yd J : 𝕄) (τ : ℝ)
    (hrem : K - K₀ - τ • D = J) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      τ • D - Yd - I • (K₀ * Y - Y * K₀) + J - I • ((K - K₀) * Y) := by
  rw [local_residual_at_sample, ← hrem]
  abel
end UnitaryProducts.Prose
