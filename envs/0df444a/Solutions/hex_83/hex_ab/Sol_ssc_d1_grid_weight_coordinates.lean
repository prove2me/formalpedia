-- Prove2me | solution 1 for ssc_d1_grid_weight_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.087704+00:00
-- url     : https://prove2.me/submissions/2722c213-02e0-4852-a4c6-4e0b0cd1a107

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination


theorem solution {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (u h : ℕ) (t : Ssc.D1.Grid a) :
    (Ssc.D1.gridWeightPoly rep u h t).eval 0 = Ssc.D1.gridWeight rep u h t ∧
    (Ssc.D1.gridWeightPoly rep u h t).comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X) =
      Ssc.D1.localGridWeight rep u h t := by
  classical
  constructor
  · simp only [Ssc.D1.gridWeightPoly,Ssc.D1.gridWeight,Polynomial.eval_prod,Polynomial.eval_pow,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,zero_sub,div_eq_mul_inv]
    apply Finset.prod_congr rfl
    intro q _
    rw [mul_comm]
  · unfold Ssc.D1.gridWeightPoly Ssc.D1.localGridWeight
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro q hq
    have neInt : rep t ≠ rep q := by
      intro eq
      have z := congrArg (fun j : ℤ => (j:Ssc.D1.Grid a)) eq
      rw [lift,lift] at z
      exact (Finset.mem_erase.mp hq).1 z.symm
    have ne : (rep t:ℚ)-(rep q:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast neInt)
    rw [Polynomial.pow_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.sub_comp,
      Polynomial.X_comp,Polynomial.C_comp]
    congr 1
    have unit : Polynomial.C (((rep t:ℚ)-rep q)⁻¹) *
        (Polynomial.C (rep t:ℚ)-Polynomial.C (rep q:ℚ)) = 1 := by
      rw [← map_sub,← map_mul,inv_mul_cancel₀ ne,map_one]
    rw [div_eq_mul_inv,map_mul]
    linear_combination (norm := ring) unit
