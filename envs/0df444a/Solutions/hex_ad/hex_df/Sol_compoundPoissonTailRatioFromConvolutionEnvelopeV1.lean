-- Prove2me | solution 1 for compoundPoissonTailRatioFromConvolutionEnvelopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:29:07.860625+00:00
-- url     : https://prove2.me/submissions/0f6fc2b9-a25b-4e44-994c-9b7cedd8ce58

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_fb.hex_78.Thm_Kyprianou_Ch07_kestenOnefoldTailRatio

open Filter
open scoped Topology
set_option autoImplicit false

private theorem poissonPositiveCountWeightedRatioLimitV1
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

open MeasureTheory Set Kyprianou.Ch07
open scoped ENNReal

theorem solution
    (G : Measure Real) [IsProbabilityMeasure G] (M : Measure Real)
    (lam C B : Real) (hLam : 0 < lam) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
      ((convolutionPower G n) (Set.Ioi x)).toReal /
      ((n : Real) * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)))
    (hEnvelope : ∀ n : Nat, 1 ≤ n → ∀ x : Real, 0 < x →
       ((convolutionPower G n) (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal ≤ C * B^n)
    (hSeries : ∀ x : Real, 0 < x → (M (Set.Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) :
    Tendsto (fun x : Real => (M (Set.Ioi x)).toReal /
      (lam * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)) := by
  let f (x : Real) (n : Nat) := ((convolutionPower G (n+1)) (Set.Ioi x)).toReal /
    (G (Set.Ioi x)).toReal
  have hTail (x : Real) (hx : 0 < x) : 0 < (G (Set.Ioi x)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPos x hx, measure_lt_top _ _⟩
  have hlim (n : Nat) : Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)) := by
    cases n with
    | zero =>
      have h₀ : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1) := tendsto_const_nhds
      have hh : Tendsto (fun x => f x 0) atTop (nhds (1 : Real)) := by
        apply h₀.congr'
        filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
        symm
        exact kestenOnefoldTailRatio G hPos x hx
      simpa using hh
    | succ n =>
      have hh := (hConv (n+1+1) (by omega)).const_mul ((n+1+1 : Nat) : Real)
      rw [mul_one] at hh
      push_cast at hh
      push_cast
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      dsimp [f]
      push_cast
      have hn : (n:Real)+1+1 ≠ 0 := by positivity
      field_simp [hn,ne_of_gt (hTail x hx)]
  have hdom : ∀ᶠ x : Real in atTop, ∀ n, |f x n| ≤ C * B^(n+1) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    intro n
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact hEnvelope (n+1) (by omega) x hx
  have hh := poissonPositiveCountWeightedRatioLimitV1 lam B C hLam.le hB hC f hlim hdom
  have hs := hh.div_const lam
  rw [div_self (ne_of_gt hLam)] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  rw [hSeries x hx]
  simp only [f,div_eq_mul_inv]
  have eqt :
      (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        (((convolutionPower G (n+1)) (Set.Ioi x)).toReal * (G (Set.Ioi x)).toReal⁻¹))
      = (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) * (G (Set.Ioi x)).toReal⁻¹ := by
    rw [← tsum_mul_right]
    exact tsum_congr (fun _ => by ring)
  rw [eqt,mul_inv_rev]
  ring
