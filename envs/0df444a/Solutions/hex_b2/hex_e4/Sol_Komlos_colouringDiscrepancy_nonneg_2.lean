-- Prove2me | solution 2 for Komlos.colouringDiscrepancy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:46.473859+00:00
-- url     : https://prove2.me/submissions/8f7e546d-e711-48b9-bdfa-edb5f144e7c7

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
theorem solution (A : Matrix m n ℝ) (χ : n → ℝ) :
    0 ≤ colouringDiscrepancy A χ := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
