-- Prove2me | solution 1 for RobustSpecClust.Est.eq_E5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:51.342136+00:00
-- url     : https://prove2.me/submissions/78f73421-180a-42be-ab66-c1dfe8e59d50

import Mathlib
import Definitions.hex_5b.hex_a3.Def_RobustSpecClust_Est_Setting

open MeasureTheory ProbabilityTheory RobustSpecClust.Est

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ ξ' : Ω → E d) (s s' σbar : ℝ) (hind : IndepFun ξ ξ' P)
    (hξ : IsSubgaussianVec P ξ s) (hξ' : IsSubgaussianVec P ξ' s')
    (hs : s ≤ σbar) (hs' : s' ≤ σbar) :
    IsSubgaussianVec P (ξ - ξ') (Real.sqrt 2 * σbar) := by
  refine ⟨mul_pos (Real.sqrt_pos.2 (by norm_num)) (hξ.1.trans_le hs), ?_⟩
  intro ν
  have hm : Measurable (fun x : E d => inner ℝ ν x) := measurable_id.const_inner
  have hsub := (hξ.2 ν).sub_of_indepFun (hξ'.2 ν) (hind.comp hm hm)
  simp only [Pi.sub_apply, inner_sub_right]
  refine ⟨hsub.integrable_exp_mul, fun t => (hsub.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
  rw [NNReal.coe_le_coe, ← Real.toNNReal_add] <;> try positivity
  apply Real.toNNReal_le_toNNReal
  rw [← add_mul, mul_pow, Real.sq_sqrt (by norm_num), two_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ hξ.1.le hs 2) (pow_le_pow_left₀ hξ'.1.le hs' 2))
    (sq_nonneg _)
