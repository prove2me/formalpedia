-- Prove2me | solution 1 for poissonPositiveCountWeightedRatioLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:11:06.158913+00:00
-- url     : https://prove2.me/submissions/db2f190f-46e3-411f-8eb2-5962599199f1

import Mathlib
open Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (lam B C : Real) (hLam : 0 ≤ lam) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^(n+1)) :
    Tendsto (fun x : Real =>
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) * f x n)
      atTop (nhds lam) := by
  let q (n : Nat) := lam^(n+1) / ((n+1).factorial : Real)
  have hq (n : Nat) : 0 ≤ q n := by dsimp [q]; positivity
  have hs : Summable (fun n : Nat => q n * (C * B^(n+1))) := by
    have hh := (Real.summable_pow_div_factorial (lam * B)).mul_left C
    have hs' := (summable_nat_add_iff (f := fun n : Nat => C * ((lam * B)^n / (n.factorial : Real))) 1).2 hh
    refine hs'.congr ?_
    intro n
    dsimp [q]
    rw [mul_pow]
    ring
  have hsum : Tendsto (fun x : Real => ∑' n : Nat, q n * f x n) atTop
      (nhds (∑' n : Nat, q n * ((n : Real)+1))) := by
    apply tendsto_tsum_of_dominated_convergence hs
      (fun n => (hLimits n).const_mul (q n))
    filter_upwards [hDom] with x hx
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq n)]
    exact mul_le_mul_of_nonneg_left (hx n) (hq n)
  have hsen (n : Nat) : q n * ((n : Real)+1) = lam * (lam^n / (n.factorial : Real)) := by
    dsimp [q]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hn : (n.factorial : Real) ≠ 0 := by positivity
    have hn' : (n : Real)+1 ≠ 0 := by positivity
    field_simp [hn,hn']
    <;> ring
  have hv : (∑' n : Nat, q n * ((n : Real)+1)) = lam * Real.exp lam := by
    simp_rw [hsen,tsum_mul_left]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hlim := hsum.const_mul (Real.exp (-lam))
  rw [hv] at hlim
  have he : Real.exp (-lam) * (lam * Real.exp lam) = lam := by
    calc
      _ = lam * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = lam := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  simpa only [he] using hlim
