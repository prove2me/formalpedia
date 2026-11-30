-- Prove2me | solution 1 for PeterfalviProblem.aeval_frobEnd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:16.740706+00:00
-- url     : https://prove2.me/submissions/583ee913-51e8-410a-894f-5ae6d655042c

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_d6.hex_5c.Thm_PeterfalviProblem_frobEnd_pow_apply

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (c : (ZMod p)[X]) (y : GaloisField p q) :
    aeval (frobEnd p q) c y
      = ∑ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).val • y ^ p ^ j := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, frobEnd_pow_apply, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_val, ZMod.cast_id]
end PeterfalviProblem
