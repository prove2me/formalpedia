-- Prove2me | solution 1 for Redheffer.redheffer_reduccion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:59.846946+00:00
-- url     : https://prove2.me/submissions/b874a88d-1312-432e-a28a-1fa78e45c6ee

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta
import Theorems.hex_73.hex_c3.Thm_Redheffer_zeta_col0
import Theorems.hex_56.hex_0d.Thm_Redheffer_redheffer_eq

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
set_option maxRecDepth 4000
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    (redheffer (N + 1)).det
      = 1 + ((zeta (N + 1)).updateCol 0 (fun i => if i = 0 then 0 else 1)).det := by
  rw [redheffer_eq]
  have hsplit : (fun _ : Fin (N + 1) => (1 : ℤ))
      = (fun i => if i = 0 then (1 : ℤ) else 0) + (fun i => if i = 0 then (0 : ℤ) else 1) := by
    funext i; by_cases h : i = 0 <;> simp [h]
  rw [hsplit, Matrix.det_updateCol_add]
  congr 1
  have hcol : (zeta (N + 1)).updateCol 0 (fun i => if i = 0 then (1 : ℤ) else 0) = zeta (N + 1) := by
    ext i j
    rw [Matrix.updateCol_apply]
    by_cases hj : j = 0
    · subst hj; rw [if_pos rfl, zeta_col0]
    · rw [if_neg hj]
  rw [hcol, det_zeta]
end Redheffer
