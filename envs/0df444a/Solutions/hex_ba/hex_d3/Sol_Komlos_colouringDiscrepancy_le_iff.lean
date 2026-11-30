-- Prove2me | solution 1 for Komlos.colouringDiscrepancy_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:36:52.556575+00:00
-- url     : https://prove2.me/submissions/cc6bf7ff-6528-4d3e-9b20-4c311a2041ec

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
theorem _root_.solution {A : Matrix m n ℝ} {χ : n → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    colouringDiscrepancy A χ ≤ C ↔ ∀ i, |∑ j, A i j * χ j| ≤ C := by
  rw [colouringDiscrepancy, pi_norm_le_iff_of_nonneg hC]
  simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
end Komlos
