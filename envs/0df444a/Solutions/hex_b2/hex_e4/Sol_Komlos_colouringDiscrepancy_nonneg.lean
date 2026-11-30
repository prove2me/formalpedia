-- Prove2me | solution 1 for Komlos.colouringDiscrepancy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:53:43.199312+00:00
-- url     : https://prove2.me/submissions/cd47c277-42d8-4ae5-87f2-3060e4966384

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
theorem _root_.solution (A : Matrix m n ℝ) (χ : n → ℝ) :
    0 ≤ colouringDiscrepancy A χ := norm_nonneg _
end Komlos
