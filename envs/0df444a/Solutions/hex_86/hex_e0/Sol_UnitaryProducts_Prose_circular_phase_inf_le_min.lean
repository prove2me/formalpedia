-- Prove2me | solution 1 for UnitaryProducts.Prose.circular_phase_inf_le_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:45.112725+00:00
-- url     : https://prove2.me/submissions/e533dc56-34fa-455e-8205-79b1af43e236

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ - θ ≤ 2 * π) :
    sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ≤ min (φ - θ) (2 * π - (φ - θ)) := by
  have hb : BddBelow (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
  refine le_min ?_ ?_
  · have h := csInf_le hb (mem_range_self (f := fun k : ℤ ↦ |θ - φ + 2 * π * k|) 0)
    rw [Int.cast_zero, mul_zero, add_zero, abs_of_nonpos (by linarith)] at h
    linarith
  · have h := csInf_le hb (mem_range_self (f := fun k : ℤ ↦ |θ - φ + 2 * π * k|) 1)
    rw [Int.cast_one, mul_one, abs_of_nonneg (by linarith)] at h
    linarith
end UnitaryProducts.Prose
