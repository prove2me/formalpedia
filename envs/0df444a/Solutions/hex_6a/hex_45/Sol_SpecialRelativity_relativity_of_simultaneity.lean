-- Prove2me | solution 1 for SpecialRelativity.relativity_of_simultaneity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:09.67493+00:00
-- url     : https://prove2.me/submissions/465fcff0-7dc0-4b45-89fa-797a5ae9cc1a

import Definitions.hex_b6.hex_24.Def_SpecialRelativity

set_option autoImplicit false

open SpecialRelativity Matrix

set_option maxRecDepth 2048

theorem solution (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    IsLorentz (boost β) ∧
    ∀ e₁ e₂ : Sp, e₁ 0 = e₂ 0 → e₁ 1 - e₂ 1 = 1 → e₁ 2 = e₂ 2 → e₁ 3 = e₂ 3 →
      ((boost β).mulVec (e₁ - e₂)) 0 ≠ 0 := by
  have hpos : 0 < 1 - β ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - β ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hgamma : gammaFactor β ^ 2 * (1 - β ^ 2) = 1 := by
    unfold gammaFactor
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    exact div_mul_cancel₀ 1 (ne_of_gt hpos)
  have hgamma_pos : 0 < gammaFactor β := by
    exact one_div_pos.mpr (Real.sqrt_pos.2 hpos)
  constructor
  · change (boost β)ᵀ * etaM * boost β = etaM
    ext i j
    rw [Matrix.mul_apply]
    simp only [etaM, Matrix.mul_diagonal, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_succ, Matrix.diagonal, minkDiag, boost, Matrix.of_apply] <;>
      simp only [Fin.ext_iff, Fin.val_succ, Fin.isValue] <;>
      norm_num <;> nlinarith [hgamma]
  · intro e₁ e₂ ht hx hy hz
    have htime : ((boost β).mulVec (e₁ - e₂)) 0 = -(β * gammaFactor β) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, boost, ht, hx]
    rw [htime]
    exact neg_ne_zero.mpr (mul_ne_zero hβ.ne' hgamma_pos.ne')

