-- Prove2me | solution 1 for BN.IsTotallyNonneg.apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:44:55.268074+00:00
-- url     : https://prove2.me/submissions/9aafb2f1-75bb-4c97-90bd-c2cad96ecce3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution {A : Matrix m n ℝ} (hA : IsTotallyNonneg A)
    (i : m) (j : n) : 0 ≤ A i j := by
  simpa [det_fin_one, submatrix_apply] using
    hA 1 (fun _ ↦ i) (fun _ ↦ j) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
end IsTotallyNonneg
end BN
