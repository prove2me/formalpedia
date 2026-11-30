-- Prove2me | solution 1 for Komlos.colouringDiscrepancy_le_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:37.136281+00:00
-- url     : https://prove2.me/submissions/561573e8-53bf-47c9-b2bf-afa08694d6f4

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Theorems.hex_f3.hex_7d.Thm_Komlos_IsColouring_abs_eq_one
public import Theorems.hex_ba.hex_d3.Thm_Komlos_colouringDiscrepancy_le_iff

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : IsColouring χ)
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    colouringDiscrepancy A χ ≤ Fintype.card n * c := by
  rw [colouringDiscrepancy_le_iff (by positivity)]
  intro i
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (g := fun _ ↦ c) ?_).trans_eq (by simp)
  intro j _
  rw [abs_mul, hχ.abs_eq_one, mul_one]
  exact hA i j
end Komlos
