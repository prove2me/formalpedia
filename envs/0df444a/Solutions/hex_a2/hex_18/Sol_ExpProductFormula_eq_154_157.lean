-- Prove2me | solution 1 for ExpProductFormula.eq_154_157
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:09.768998+00:00
-- url     : https://prove2.me/submissions/3f9888f4-cc65-4413-86ef-8897847b1f6a

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

open NormedSpace ExpProductFormula

open scoped Matrix.Norms.Operator in
private lemma exp_sigmaX (a : ℝ) :
    exp (a • sigmaX) =
      !![((Real.cosh a : ℝ) : ℂ), ((Real.sinh a : ℝ) : ℂ); ((Real.sinh a : ℝ) : ℂ),
        ((Real.cosh a : ℝ) : ℂ)] := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  let d : Fin 2 → ℂ := ![(a : ℂ), -(a : ℂ)]
  have hu : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [H, Matrix.det_fin_two]
  have h : SemiconjBy H (Matrix.diagonal d) (a • sigmaX) := by
    unfold SemiconjBy
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [H, d, sigmaX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Complex.real_smul]
  have he : H * exp (Matrix.diagonal d) = exp (a • sigmaX) * H := h.exp_right
  apply hu.mul_right_cancel
  rw [← he, Matrix.exp_diagonal]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [H, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      ← Complex.exp_eq_exp_ℂ, Real.cosh_eq, Real.sinh_eq] <;> ring

theorem solution :
    (∀ a : ℝ, exp (a • sigmaX) =
      !![((Real.cosh a : ℝ) : ℂ), ((Real.sinh a : ℝ) : ℂ); ((Real.sinh a : ℝ) : ℂ),
        ((Real.cosh a : ℝ) : ℂ)]) ∧
    ∀ a : ℝ, 0 < a →
      (∀ s s' : Fin 2, exp (a • sigmaX) s s' =
        ((Real.exp (gammaT a * spinVal s * spinVal s' + deltaT a) : ℝ) : ℂ)) ∧
      Real.exp (gammaT a + deltaT a) = Real.cosh a ∧
      Real.exp (-gammaT a + deltaT a) = Real.sinh a := by
  refine ⟨exp_sigmaX, ?_⟩
  intro a ha
  have hs := Real.sinh_pos_iff.mpr ha
  have hc := Real.cosh_pos a
  have hg : gammaT a = -(1 / 2) * (Real.log (Real.sinh a) - Real.log (Real.cosh a)) := by
    rw [gammaT, Real.tanh_eq_sinh_div_cosh, Real.log_div hs.ne' hc.ne']
  have hd : deltaT a = (1 / 2) * (Real.log (Real.sinh a) + Real.log (Real.cosh a)) := by
    rw [deltaT, Real.sinh_two_mul, ← Real.log_mul hs.ne' hc.ne']
    congr 2
    ring
  have hp : Real.exp (gammaT a + deltaT a) = Real.cosh a := by
    rw [show gammaT a + deltaT a = Real.log (Real.cosh a) by rw [hg, hd]; ring,
      Real.exp_log hc]
  have hm : Real.exp (-gammaT a + deltaT a) = Real.sinh a := by
    rw [show -gammaT a + deltaT a = Real.log (Real.sinh a) by rw [hg, hd]; ring,
      Real.exp_log hs]
  refine ⟨?_, hp, hm⟩
  intro s s'
  rw [exp_sigmaX]
  fin_cases s <;> fin_cases s' <;> simp [spinVal, hp, hm]
