-- Prove2me | solution 1 for DriftVarCtrl.FixedLB.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:34.846583+00:00
-- url     : https://prove2.me/submissions/8a8483b7-73c1-440a-bcc0-074809dd3673

import Mathlib
import Definitions.hex_b7.hex_35.Def_DriftVarCtrl_FixedLB_Model
import Definitions.hex_e2.hex_1d.Def_DriftVarCtrl_FixedLB_Constants
import Definitions.hex_2c.hex_6f.Def_DriftVarCtrl_FixedLB_TwoInterval

open DriftVarCtrl.FixedLB

private lemma branch_eq (W : ℝ → ℝ) (h μ σ r B A C x : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (hr : r = 2 * μ / σ ^ 2)
    (hW : ∀ t, W t = -(h / μ) * t + B + A * (Real.exp (-r * t) - C)) :
    deriv W x = -(h / μ) - A * r * Real.exp (-r * x) ∧
    h + μ * deriv W x + σ ^ 2 / 2 * deriv (deriv W) x = 0 := by
  have he (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-r * z))
      (Real.exp (-r * t) * -r) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-r)).exp
  have hd : deriv W = fun t => -(h / μ) - A * r * Real.exp (-r * t) := by
    funext t
    rw [funext hW, ((((hasDerivAt_id' t).const_mul (-(h / μ))).add_const B).fun_add
      (((he t).sub_const C).const_mul A)).deriv]
    ring
  refine ⟨congrFun hd x, ?_⟩
  rw [hd, (((he x).const_mul (A * r)).const_sub (-(h / μ))).deriv]
  have hr' : σ ^ 2 * r = 2 * μ := by
    rw [hr, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
  have h0 : μ * (h / μ) = h := mul_div_cancel₀ _ hμ.ne'
  linear_combination -h0 + (A * r * Real.exp (-r * x) / 2) * hr'

theorem solution (p : Params) (hv : v p .one < v p .two) (S : ℝ) (hS : S ∈ Set.Icc 0 p.U)
    (h₂' : ℝ) (hh₂ : 0 < h₂') :
    f1 p S h₂' = -(p.σ₁ ^ 2 / p.σ₂ ^ 2) * f2 p S h₂' := by
  obtain ⟨hd₁, he₁⟩ := branch_eq (V0S p S h₂') p.h₁ p.μ₁ p.σ₁ (v p .one)
    0 (A1 p S h₂') 1 S p.hμ₁ p.hσ₁ rfl (by intro t; rw [add_zero]; rfl)
  obtain ⟨hd₂, he₂⟩ := branch_eq (VSU p S h₂') h₂' p.μ₂ p.σ₂ (v p .two)
    ((p.M * p.μ₂ + h₂' * p.U) / p.μ₂) (A3 p S h₂') (Real.exp (-v p .two * p.U))
    S p.hμ₂ p.hσ₂ rfl (fun _ => rfl)
  have hv₁ : 0 < v p .one :=
    div_pos (mul_pos (by norm_num) p.hμ₁) (pow_pos p.hσ₁ 2)
  have hp : deriv (V0S p S h₂') S = deriv (VSU p S h₂') S := by
    rw [hd₁, hd₂, A1, div_mul_cancel₀ _ hv₁.ne',
      mul_assoc _ (Real.exp (v p .one * S)) _, ← Real.exp_add, neg_mul (v p .one) S,
      add_neg_cancel, Real.exp_zero]
    ring
  unfold f1 f2 F1 F2
  rw [hp] at he₁ ⊢
  conv_rhs => rw [neg_mul, div_mul_eq_mul_div, ← neg_div]
  rw [eq_div_iff (pow_ne_zero 2 p.hσ₂.ne')]
  linear_combination p.σ₂ ^ 2 * he₁ + p.σ₁ ^ 2 * he₂
