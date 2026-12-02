-- Prove2me | solution 1 for UnitaryProducts.switchTime_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:43.942171+00:00
-- url     : https://prove2.me/submissions/b8ed537e-8d69-421d-b368-60df3941bec0

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j) : Monotone (switchTime τ) :=
  monotone_nat_of_le_succ fun j ↦ by rw [switchTime_succ]; linarith [hτ j]
end UnitaryProducts
