-- Prove2me | solution 1 for Redheffer.redheffer_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:20.335242+00:00
-- url     : https://prove2.me/submissions/d9b723bd-3faf-4683-8818-c3ea39d59944

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_7f.hex_37.Thm_Redheffer_redheffer_de_crux
import Theorems.hex_f3.hex_e9.Thm_Redheffer_crux_general
import Theorems.hex_e0.hex_18.Thm_Redheffer_suma_a_mertens

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) : (redheffer (N + 1)).det = mertens (N + 1) := by
  apply redheffer_de_crux
  rw [crux_general]
  have heq := suma_a_mertens N
  rw [← heq]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = 0 <;> simp [h, murow]
end Redheffer
