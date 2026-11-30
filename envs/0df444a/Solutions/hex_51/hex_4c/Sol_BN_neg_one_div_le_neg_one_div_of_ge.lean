-- Prove2me | solution 1 for BN.neg_one_div_le_neg_one_div_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:46.860678+00:00
-- url     : https://prove2.me/submissions/8897bfe1-5f8a-41b8-ab95-fd2ca8f0f48d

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
import Theorems.hex_72.hex_a5.Thm_BN_neg_one_div_le_neg_one_div

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {tα tj : ℝ} (hα : 0 < tα) (hj : 0 < tj) (h : tj ≤ tα) :
    -1 / tj ≤ -1 / tα :=
  neg_one_div_le_neg_one_div hj hα h
end BN
