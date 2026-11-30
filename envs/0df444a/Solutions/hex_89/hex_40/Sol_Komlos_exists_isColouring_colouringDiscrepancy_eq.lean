-- Prove2me | solution 1 for Komlos.exists_isColouring_colouringDiscrepancy_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:06.51198+00:00
-- url     : https://prove2.me/submissions/efe800d1-9ef1-491b-9741-a501202a617a

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Theorems.hex_c8.hex_63.Thm_Komlos_isColouring_ofBool

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution (A : Matrix m n ℝ) :
    ∃ χ, IsColouring χ ∧ colouringDiscrepancy A χ = discrepancy A := by
  obtain ⟨b, hb⟩ := Finite.exists_min fun b : n → Bool ↦ colouringDiscrepancy A (ofBool b)
  exact ⟨ofBool b, isColouring_ofBool b,
    le_antisymm (le_ciInf hb) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b)⟩
end Komlos
