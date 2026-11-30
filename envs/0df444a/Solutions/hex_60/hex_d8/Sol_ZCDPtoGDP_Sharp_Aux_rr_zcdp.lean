-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.rr_zcdp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:17.102942+00:00
-- url     : https://prove2.me/submissions/b5068150-348d-4449-bcad-18279e93413f

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_a1.hex_ca.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi_logit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_BERN3
open ZCDPtoGDP.Sharp

lemma mono_Ici {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x, 1 < x → 0 ≤ f' x) :
    MonotoneOn f (Set.Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact h0 x hx

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
  have he : Real.sinh / Real.cosh = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [he] at h
  refine h.congr_deriv ?_
  have := Real.cosh_sq_sub_sinh_sq x
  rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by nlinarith [this]]

lemma tanh_le (x σ : ℝ) (hx : 0 ≤ x) (hσ : 1 ≤ σ) : Real.tanh (σ * x) ≤ σ * Real.tanh x := by
  have hm : MonotoneOn (fun s => s * Real.tanh x - Real.tanh (s * x)) (Set.Ici 1) := by
    refine mono_Ici (f' := fun s => Real.tanh x - 1 / Real.cosh (s * x) ^ 2 * x) ?_ ?_
    · intro s
      have h1 := (hasDerivAt_tanh (s * x)).comp s ((hasDerivAt_id' s).mul_const x)
      have h2 := (hasDerivAt_id' s).mul_const (Real.tanh x)
      refine (h2.sub h1).congr_deriv ?_
      ring
    · intro s hs
      have hc1 := Real.cosh_pos x
      have hc2 := Real.cosh_pos (s * x)
      have hcc : Real.cosh x ≤ Real.cosh (s * x) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (by nlinarith)]
        nlinarith
      have hsh : x ≤ Real.sinh x * Real.cosh x := by
        have := (Real.self_le_sinh_iff (x := 2 * x)).2 (by linarith)
        rw [Real.sinh_two_mul] at this; linarith
      rw [Real.tanh_eq_sinh_div_cosh]
      have e1 : 1 / Real.cosh (s * x) ^ 2 * x ≤ 1 / Real.cosh x ^ 2 * x := by
        apply mul_le_mul_of_nonneg_right _ hx
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hc1.le hcc 2
      have e2 : 1 / Real.cosh x ^ 2 * x ≤ Real.sinh x / Real.cosh x := by
        rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hc1]
        nlinarith
      linarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hσ) hσ
  simp only [one_mul] at this
  linarith

lemma hasDerivAt_h (x : ℝ) : HasDerivAt hFun (Real.tanh (x / 2) / 2) x := by
  have hc := Real.cosh_pos (x / 2)
  have h := (((hasDerivAt_id' x).div_const 2).cosh).log hc.ne'
  unfold hFun
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]; ring

lemma h_even (x : ℝ) : hFun (-x) = hFun x := by
  unfold hFun; rw [neg_div, Real.cosh_neg]

lemma main_ineq_nonneg (t σ : ℝ) (ht : 0 ≤ t) (hσ : 1 ≤ σ) :
    hFun (σ * t) - hFun t ≤ (σ ^ 2 - 1) / 4 * (t * Real.tanh (t / 2)) := by
  have hm : MonotoneOn (fun s => (s ^ 2 - 1) / 4 * (t * Real.tanh (t / 2)) - hFun (s * t) + hFun t)
      (Set.Ici 1) := by
    refine mono_Ici (f' := fun s => s / 2 * (t * Real.tanh (t / 2)) -
      Real.tanh (s * t / 2) / 2 * t) ?_ ?_
    · intro s
      have h1 := (hasDerivAt_h (s * t)).comp s ((hasDerivAt_id' s).mul_const t)
      have h2 := (((hasDerivAt_id' s).pow 2).sub_const 1).div_const 4 |>.mul_const
        (t * Real.tanh (t / 2))
      refine ((h2.sub h1).add_const (hFun t)).congr_deriv ?_
      norm_num <;> ring_nf <;> simp
    · intro s hs
      have := tanh_le (t / 2) s (by linarith) hs.le
      rw [show s * t / 2 = s * (t / 2) by ring]
      nlinarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hσ) hσ
  simp only [one_pow, sub_self, zero_div, zero_mul, one_mul, sub_add_cancel] at this
  linarith

lemma main_ineq (t σ : ℝ) (hσ : 1 ≤ σ) :
    hFun (σ * t) - hFun t ≤ (σ ^ 2 - 1) / 4 * (t * Real.tanh (t / 2)) := by
  rcases le_total 0 t with ht | ht
  · exact main_ineq_nonneg t σ ht hσ
  · have := main_ineq_nonneg (-t) σ (by linarith) hσ
    rw [show σ * -t = -(σ * t) by ring, h_even, h_even, neg_div, Real.tanh_neg] at this
    linarith

lemma num_le (t η : ℝ) (hη : 1 < η) :
    (hFun ((2 * η - 1) * t) - hFun t) / (η - 1) ≤ t * Real.tanh (t / 2) * η := by
  rw [div_le_iff₀ (by linarith)]
  have := main_ineq t (2 * η - 1) (by linarith)
  nlinarith

end ZG_BERN3

open ZCDPtoGDP.Sharp in
theorem solution (t η : ℝ) (hη : 1 < η) :
    renyiDiv η (bern (Real.sigmoid t)) (bern (Real.sigmoid (-t))) ≤
      ((t * Real.tanh (t / 2) * η : ℝ) : EReal) ∧
    renyiDiv η (bern (Real.sigmoid (-t))) (bern (Real.sigmoid t)) ≤
      ((t * Real.tanh (t / 2) * η : ℝ) : EReal) := by
  rw [ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη, ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη]
  constructor
  · rw [EReal.coe_le_coe_iff]
    rw [show η * t + (1 - η) * -t = (2 * η - 1) * t by ring, ZG_BERN3.h_even]
    convert ZG_BERN3.num_le t η hη using 2; ring
  · rw [EReal.coe_le_coe_iff]
    rw [show η * -t + (1 - η) * t = -((2 * η - 1) * t) by ring, ZG_BERN3.h_even, ZG_BERN3.h_even]
    convert ZG_BERN3.num_le t η hη using 2; ring
