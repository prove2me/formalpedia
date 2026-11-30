-- Prove2me | solution 1 for BN.neg_one_div_le_neg_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:44:47.045262+00:00
-- url     : https://prove2.me/submissions/11f114cd-e900-465e-8457-da1d2a678ee2

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≤ t) :
    -1 / s ≤ -1 / t := by
  rw [neg_div, neg_div, neg_le_neg_iff, one_div, one_div]
  exact (inv_le_inv₀ ht hs).mpr h
end BN
