-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_cell_lengths
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:04.300981+00:00
-- url     : https://prove2.me/submissions/d68af28a-dadf-44fc-9e3c-20bd4ce035a0

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (N : ℕ) :
    roundedClockDuration 1 N 0 = 1/(2*N) ∧
    roundedClockDuration 1 N N = 1/(2*N) ∧
    ∀ j, 0 < j → j < N → roundedClockDuration 1 N j = 1/N :=
  ⟨if_pos (Or.inl rfl), if_pos (Or.inr rfl), fun j hj hjN ↦ if_neg (by omega)⟩
end UnitaryProducts.Paper
