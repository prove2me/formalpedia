-- Prove2me | solution 1 for BN.mul_inv_of_isUnit_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:04:25.175263+00:00
-- url     : https://prove2.me/submissions/c2d5959a-3e8d-4e91-8f5b-14a318b26819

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
import Theorems.hex_8f.hex_05.Thm_BN_isUnit_det_of_isUnit

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : IsUnit A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A (isUnit_det_of_isUnit h)
end BN
