-- Prove2me | solution 1 for UnitaryProducts.Prose.local_commutator_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:17.440122+00:00
-- url     : https://prove2.me/submissions/2196804b-6658-4cdd-84fd-75e5d389fa20

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (K K₀ Y : 𝕄) :
    K * Y - Y * K₀ = (K₀ * Y - Y * K₀) + (K - K₀) * Y := by
  simp only [sub_mul]
  abel
end UnitaryProducts.Prose
