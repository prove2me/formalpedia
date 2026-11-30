-- Prove2me | solution 1 for BN.vecMulVec_sub_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:54:30.619947+00:00
-- url     : https://prove2.me/submissions/708d0a68-b16c-4c0b-a722-d390eafb4626

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [DecidableEq n] {i j : n} (hij : i ≠ j)
    (a b : n) :
    vecMulVec (e i - e j) (e i - e j) a b =
      if a = i ∧ b = i then 1
      else if a = j ∧ b = j then 1
      else if a = i ∧ b = j then -1
      else if a = j ∧ b = i then -1
      else 0 := by
  simp only [vecMulVec_apply, sub_single_apply hij]
  split_ifs <;> simp_all
end BN
