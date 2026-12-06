-- Prove2me | solution 1 for ssc_d1_mode_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.269251+00:00
-- url     : https://prove2.me/submissions/315ddb93-1481-4c71-86b7-81427f76ba3d

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
private theorem geomBound (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (Finset.range n).sum (fun j => Real.exp (-(x*((j:ℝ)+1)))) ≤ 1/x := by
  let z := Real.exp (-x)
  have hz : 0 < z := Real.exp_pos _
  have small : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have geometric := (hasSum_geometric_of_lt_one hz.le small).mul_left z
  have term (j : ℕ) : Real.exp (-(x*((j:ℝ)+1))) = z * z^j := by
    rw [show -(x*((j:ℝ)+1)) = ((j+1:ℕ):ℝ)*(-x) by push_cast; ring, Real.exp_nat_mul, pow_succ']
  simp_rw [term]
  calc
    _ ≤ z*(1-z)⁻¹ := sum_le_hasSum _ (fun j _ => by positivity) geometric
    _ = 1/(Real.exp x-1) := by
      have high : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      dsimp [z]
      rw [Real.exp_neg]
      field_simp
    _ ≤ 1/x := one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

theorem solution (n : ℕ) (θ : ℝ) (positive : 0 < θ) :
    (Finset.range n).sum (fun j => -Real.log (1 - Real.exp (-(θ*((j:ℝ)+1))))) ≤
      (∑' h : ℕ, 1/((h:ℝ)+1)^2) / θ := by
  let a := fun j : ℕ => Real.exp (-(θ*((j:ℝ)+1)))
  have small (j : ℕ) : |a j| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos positive (by positivity)))
  have series (J : Finset ℕ) : HasSum (fun h : ℕ =>
      J.sum (fun j => a j ^ (h+1) / ((h:ℝ)+1))) (J.sum (fun j => -Real.log (1-a j))) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      simpa [Finset.sum_insert hj] using (Real.hasSum_pow_div_log_of_abs_lt_one (small j)).add ih
  have summable : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    have origin := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective Nat.succ_injective
    simpa [Function.comp_def] using origin
  apply hasSum_le _ (series (Finset.range n)) (summable.hasSum.div_const θ)
  intro h
  rw [← Finset.sum_div]
  have exponent (j : ℕ) : a j ^ (h+1) =
      Real.exp (-((θ*((h:ℝ)+1))*((j:ℝ)+1))) := by
    dsimp [a]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [exponent]
  calc
    _ ≤ (1/(θ*((h:ℝ)+1))) / ((h:ℝ)+1) :=
      div_le_div_of_nonneg_right (geomBound n _ (mul_pos positive (by positivity))) (by positivity)
    _ = (1/((h:ℝ)+1)^2)/θ := by field_simp
