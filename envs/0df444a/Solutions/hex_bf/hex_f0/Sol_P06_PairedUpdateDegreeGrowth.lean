-- Prove2me | solution 1 for P06_PairedUpdateDegreeGrowth
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:51:52.97213+00:00
-- url     : https://prove2.me/submissions/ac0dd674-dec2-4df6-b465-5be78577db7f

import Definitions.hex_f1.hex_b0.Def_LiteralRATDegree
import Mathlib.Tactic.Ring

noncomputable section
namespace LiteralRATDegree
open MvPolynomial

private theorem restricted_pair (n : Nat) :
    ∀ side : Bool, aeval zeroPivots (pairCoordinate n side) = X () ^ (2 ^ n) := by
  induction n with
  | zero => intro side; simp [pairCoordinate, zeroPivots, rawPivot, rawT]
  | succ n ih =>
      intro side
      simp only [pairCoordinate, map_add, map_mul, map_one, ih false, ih true]
      simp [zeroPivots, rawPivot, pow_add, Nat.mul_two]

private theorem subst_degree (p : Poly) :
    (aeval zeroPivots p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (le_totalDegree hm)
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (totalDegree_pow _ _).trans
  calc
    m i * totalDegree (zeroPivots i) ≤ m i * 1 :=
      Nat.mul_le_mul_left _ (by cases i <;> simp [zeroPivots])
    _ = m i := by simp

theorem composed_degree : Statement := by
  intro d
  constructor
  · exact restricted_pair d
  · have h := subst_degree (coordinate d)
    change totalDegree (aeval zeroPivots (pairCoordinate d false)) ≤
      (coordinate d).totalDegree at h
    rw [restricted_pair d false] at h
    simpa using h

end LiteralRATDegree

theorem solution : LiteralRATDegree.Statement := LiteralRATDegree.composed_degree

#print axioms solution
