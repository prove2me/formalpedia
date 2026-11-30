-- Prove2me | solution 1 for LindbladTolerant.Testing.poisson_tv_hellinger_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:07:26.567943+00:00
-- url     : https://prove2.me/submissions/3fc22265-adc5-4ab5-84c1-7bec03a0a96b

import Definitions.hex_ca.hex_ce.Def_LindbladTolerant_Testing_lower_bound_model

set_option autoImplicit false
open scoped ComplexOrder BigOperators
open LindbladTolerant.Testing

namespace LB1Aux

lemma hasSum_expSer (c x : ℝ) :
    HasSum (fun r : ℕ => Real.exp c * x ^ r / (r.factorial : ℝ)) (Real.exp c * Real.exp x) := by
  have := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp c)
  rw [← Real.exp_eq_exp_ℝ] at this
  simp_rw [mul_div_assoc]; exact this

lemma pm_nonneg (a : ℝ) (ha : 0 ≤ a) (r : ℕ) : 0 ≤ poissonMass a r := by
  unfold poissonMass; positivity

lemma pm_hasSum (a : ℝ) : HasSum (poissonMass a) 1 := by
  have := hasSum_expSer (-a) a
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  exact this

lemma sqrt_mul_pm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    Real.sqrt (poissonMass a r) * Real.sqrt (poissonMass b r) =
      Real.exp (-(a+b)/2) * (Real.sqrt a * Real.sqrt b) ^ r / (r.factorial : ℝ) := by
  rw [← Real.sqrt_mul (pm_nonneg a ha r)]
  have hR : 0 ≤ Real.exp (-(a+b)/2) * (Real.sqrt a * Real.sqrt b) ^ r / (r.factorial : ℝ) := by
    positivity
  rw [← Real.sqrt_sq hR]
  congr 1
  have e1 : Real.exp (-(a+b)/2) ^ 2 = Real.exp (-a) * Real.exp (-b) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : ((Real.sqrt a * Real.sqrt b) ^ r) ^ 2 = a ^ r * b ^ r := by
    rw [← pow_mul, mul_comm r 2, pow_mul, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_pow]
  unfold poissonMass
  rw [div_pow, mul_pow, e1, e2]
  ring

theorem main (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    poissonTV a b ≤ Real.sqrt (1 - Real.exp (-(Real.sqrt b - Real.sqrt a)^2)) := by
  set p := poissonMass a with hpdef
  set q := poissonMass b with hqdef
  set A := Real.exp (-(Real.sqrt b - Real.sqrt a)^2 / 2) with hA
  have hp0 : ∀ r, 0 ≤ p r := pm_nonneg a ha
  have hq0 : ∀ r, 0 ≤ q r := pm_nonneg b hb
  have hp : HasSum p 1 := pm_hasSum a
  have hq : HasSum q 1 := pm_hasSum b
  set u : ℕ → ℝ := fun r => Real.sqrt (p r) with hu
  set v : ℕ → ℝ := fun r => Real.sqrt (q r) with hv
  have huv : HasSum (fun r => u r * v r) A := by
    have h := hasSum_expSer (-(a+b)/2) (Real.sqrt a * Real.sqrt b)
    have hA' : Real.exp (-(a+b)/2) * Real.exp (Real.sqrt a * Real.sqrt b) = A := by
      rw [hA, ← Real.exp_add]; congr 1
      have := Real.sq_sqrt ha; have := Real.sq_sqrt hb; nlinarith
    rw [hA'] at h
    have e : (fun r => u r * v r) = fun r : ℕ => Real.exp (-(a+b)/2) *
        (Real.sqrt a * Real.sqrt b) ^ r / (r.factorial : ℝ) := by
      funext r; exact sqrt_mul_pm a b ha hb r
    rw [e]; exact h
  have hu2 : ∀ r, u r ^ 2 = p r := fun r => Real.sq_sqrt (hp0 r)
  have hv2 : ∀ r, v r ^ 2 = q r := fun r => Real.sq_sqrt (hq0 r)
  have hS1 : HasSum (fun r => (u r - v r) ^ 2) (2 - 2 * A) := by
    have := (hp.add hq).sub (huv.mul_left 2)
    have e : (fun r => (u r - v r) ^ 2) = fun r => p r + q r - 2 * (u r * v r) := by
      funext r; rw [← hu2 r, ← hv2 r]; ring
    rw [e, show (2:ℝ) - 2 * A = 1 + 1 - 2 * A by ring]; exact this
  have hS2 : HasSum (fun r => (u r + v r) ^ 2) (2 + 2 * A) := by
    have := (hp.add hq).add (huv.mul_left 2)
    have e : (fun r => (u r + v r) ^ 2) = fun r => p r + q r + 2 * (u r * v r) := by
      funext r; rw [← hu2 r, ← hv2 r]; ring
    rw [e, show (2:ℝ) + 2 * A = 1 + 1 + 2 * A by ring]; exact this
  have habs : ∀ r, |p r - q r| = |u r - v r| * (u r + v r) := by
    intro r
    have h1 : p r - q r = (u r - v r) * (u r + v r) := by rw [← hu2 r, ← hv2 r]; ring
    have h2 : 0 ≤ u r + v r := by positivity
    rw [h1, abs_mul, abs_of_nonneg h2]
  have hpart : ∀ N, ∑ r ∈ Finset.range N, |p r - q r| ≤
      Real.sqrt ((2 - 2 * A) * (2 + 2 * A)) := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun r => |u r - v r|) (fun r => u r + v r)
    have h1 : ∑ r ∈ Finset.range N, |u r - v r| ^ 2 ≤ 2 - 2 * A := by
      simp_rw [sq_abs]
      exact sum_le_hasSum _ (fun r _ => sq_nonneg _) hS1
    have h2 : ∑ r ∈ Finset.range N, (u r + v r) ^ 2 ≤ 2 + 2 * A :=
      sum_le_hasSum _ (fun r _ => sq_nonneg _) hS2
    have hs0 : 0 ≤ ∑ r ∈ Finset.range N, |p r - q r| :=
      Finset.sum_nonneg (fun r _ => abs_nonneg _)
    have hle : (∑ r ∈ Finset.range N, |p r - q r|) ^ 2 ≤ (2 - 2 * A) * (2 + 2 * A) := by
      simp_rw [habs]
      refine hcs.trans ?_
      exact mul_le_mul h1 h2 (Finset.sum_nonneg (fun r _ => sq_nonneg _))
        (le_trans (Finset.sum_nonneg (fun r _ => sq_nonneg _)) h1)
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hle
  have htv : ∑' r, |p r - q r| ≤ Real.sqrt ((2 - 2 * A) * (2 + 2 * A)) :=
    Real.tsum_le_of_sum_range_le (fun r => abs_nonneg _) hpart
  have hA2 : A ^ 2 = Real.exp (-(Real.sqrt b - Real.sqrt a)^2) := by
    rw [hA, sq, ← Real.exp_add]; ring_nf
  have hfin : Real.sqrt ((2 - 2 * A) * (2 + 2 * A)) / 2 =
      Real.sqrt (1 - Real.exp (-(Real.sqrt b - Real.sqrt a)^2)) := by
    rw [← hA2, show (2 - 2 * A) * (2 + 2 * A) = 2 ^ 2 * (1 - A ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  unfold poissonTV
  rw [← hfin]
  exact div_le_div_of_nonneg_right htv (by norm_num)

end LB1Aux

theorem solution (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    poissonTV a b ≤ Real.sqrt (1 - Real.exp (-(Real.sqrt b - Real.sqrt a)^2)) :=
  LB1Aux.main a b ha hb
