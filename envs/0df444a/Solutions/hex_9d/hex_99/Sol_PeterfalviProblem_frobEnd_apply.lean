-- Prove2me | solution 1 for PeterfalviProblem.frobEnd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:25.623832+00:00
-- url     : https://prove2.me/submissions/c9f72064-65ce-42e6-b7ff-06e7c2c6697d

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (y : GaloisField p q) : frobEnd p q y = y ^ p := by
  simp [frobEnd, ZMod.card p]
end PeterfalviProblem
