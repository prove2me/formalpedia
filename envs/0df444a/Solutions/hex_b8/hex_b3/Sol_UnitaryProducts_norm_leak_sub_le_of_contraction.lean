-- Prove2me | solution 1 for UnitaryProducts.norm_leak_sub_le_of_contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:44.8278+00:00
-- url     : https://prove2.me/submissions/a77c8d5c-a3e9-4956-9c48-0d43ac4b5ffc

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Theorems.hex_65.hex_f2.Thm_UnitaryProducts_norm_le_one_of_isStarProjection

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {P₀ P₀' Pₜ Pₜ' U U' : 𝕄} (hP₀ : IsStarProjection P₀)
    (hP₀' : IsStarProjection P₀') (hPₜ' : IsStarProjection Pₜ') (hU : ‖U‖ ≤ 1) :
    ‖(1 - Pₜ') * U' * P₀' - (1 - Pₜ) * U * P₀‖
      ≤ ‖Pₜ - Pₜ'‖ + ‖U' - U‖ + ‖P₀' - P₀‖ := by
  have hsplit : (1 - Pₜ') * U' * P₀' - (1 - Pₜ) * U * P₀ = (Pₜ - Pₜ') * U * P₀
      + (1 - Pₜ') * (U' - U) * P₀' + (1 - Pₜ') * U * (P₀' - P₀) := by noncomm_ring
  have h1 := norm_le_one_of_isStarProjection hP₀
  have h1' := norm_le_one_of_isStarProjection hP₀'
  have h2 := norm_le_one_of_isStarProjection hPₜ'.one_sub
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · simpa using norm_mul_le_of_le (norm_mul_le_of_le le_rfl hU) h1
  · simpa using norm_mul_le_of_le (norm_mul_le_of_le h2 le_rfl) h1'
  · simpa using norm_mul_le_of_le (norm_mul_le_of_le h2 hU) le_rfl
end UnitaryProducts
