-- Prove2me | solution 1 for D1Bound5.finiteFixedHomogeneous_neg
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:36:43.931361+00:00
-- url     : https://prove2.me/submissions/54ace097-a346-45d9-a4de-7bc53ff5c6b4

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_98.hex_62.Def_D1Bound5_FiniteHomogeneousTwo_Definitions

section
namespace D1Bound5
open QuadInt



/-- Simultaneous negation changes a homogeneous polynomial only by its
degree sign, so the evaluated coefficient norm is preserved. -/
theorem _root_.solution {R : Type*} [CommRing R]
    (n : ℕ) (v : Fin (n+1) → ℤ) (x y : R) :
    finiteHomogeneousTwo n v (-x) (-y) = (-1)^n*finiteHomogeneousTwo n v x y := by
  unfold finiteHomogeneousTwo
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j : ℕ) ≤ n := by omega
  have hsum : (j : ℕ)+(n-(j : ℕ)) = n := by omega
  rw [neg_pow x (j : ℕ), neg_pow y (n-(j : ℕ))]
  calc
    _ = ((-1 : R)^(j : ℕ)*(-1)^(n-(j : ℕ)))*
        ((v j : R)*x^(j : ℕ)*y^(n-(j : ℕ))) := by ring
    _ = _ := by rw [←pow_add,hsum]




end D1Bound5
end
