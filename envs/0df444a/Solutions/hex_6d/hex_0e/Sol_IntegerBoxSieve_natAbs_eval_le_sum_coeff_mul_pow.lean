-- Prove2me | solution 1 for IntegerBoxSieve.natAbs_eval_le_sum_coeff_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:54:41.217219+00:00
-- url     : https://prove2.me/submissions/bedd64f7-1c72-416a-b7fe-408d5726908d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve

open scoped Classical





/-- The sum of the absolute values of the coefficients gives a uniform
growth bound on an integer box. -/
theorem _root_.solution {σ : Type*} [Fintype σ] (F : MvPolynomial σ ℤ)
    (u : σ → ℤ) (M : ℕ) (h : ∀ i, (u i).natAbs ≤ M) :
    (F.eval u).natAbs ≤ (∑ m ∈ F.support, (F.coeff m).natAbs) * (M+1)^F.totalDegree := by
  classical
  rw [MvPolynomial.eval_eq,Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul_left
  change Int.natAbsHom (∏ i ∈ m.support, u i ^ m i) ≤ _
  rw [map_prod]
  simp only [Int.natAbsHom_apply, Int.natAbs_pow]
  have hd : m.degree ≤ F.totalDegree := Finset.le_sup (f := Finsupp.degree) hm
  calc
    _ ≤ ∏ i ∈ m.support, (M+1)^m i :=
      Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left ((h i).trans (Nat.le_succ _)) _
    _ = (M+1)^m.degree := by rw [Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd





end IntegerBoxSieve

end
