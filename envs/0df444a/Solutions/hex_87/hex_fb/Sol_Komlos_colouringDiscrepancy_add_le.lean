-- Prove2me | solution 1 for Komlos.colouringDiscrepancy_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:47.024528+00:00
-- url     : https://prove2.me/submissions/5acb7344-d749-4586-b3a8-591f2f2a263c

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution (A B : Matrix m n ℝ) (χ : n → ℝ) :
    colouringDiscrepancy (A + B) χ ≤ colouringDiscrepancy A χ + colouringDiscrepancy B χ := by
  simpa [colouringDiscrepancy, add_mulVec] using norm_add_le (A *ᵥ χ) (B *ᵥ χ)
end Komlos
