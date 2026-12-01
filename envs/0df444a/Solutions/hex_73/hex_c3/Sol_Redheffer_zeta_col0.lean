-- Prove2me | solution 1 for Redheffer.zeta_col0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:01.325735+00:00
-- url     : https://prove2.me/submissions/f4343216-bb17-48fc-8907-1ab42d607019

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
set_option maxRecDepth 4000
namespace Redheffer
theorem _root_.solution (N : ℕ) (i : Fin (N + 1)) :
    zeta (N + 1) i 0 = (if i = 0 then 1 else 0) := by
  simp only [zeta]
  by_cases h : i = 0
  · subst h; norm_num
  · rw [if_neg h, if_neg]
    intro hd
    simp only [Fin.val_zero] at hd
    have := Nat.le_of_dvd (by omega) hd
    have hi : (i : ℕ) ≠ 0 := fun hh => h (Fin.ext (by simpa using hh))
    omega
end Redheffer
