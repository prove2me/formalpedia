-- Prove2me | solution 1 for KLP2012.Bridges.discountedMeshPaymentLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:15.30006+00:00
-- url     : https://prove2.me/submissions/b2a34226-f52d-4607-b43a-0fc95ed33e0b

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution (l : ℝ → ℝ) (q θ h : ℝ)
    (hq : 0≤q) (hθ : 0≤θ) (hh : 0≤h) (hl : ∀ t,0≤l t)
    (hlI : ∀ a b,IntervalIntegrable l volume a b)
    (u : ℕ → ℝ) (k : ℕ) (hu : Monotone u) (hu0 : u 0=0)
    (hStop : θ≤u k) (hMesh : ∀ i<k,u (i+1)-u i≤h) :
    (∫ t in (0:ℝ)..θ,Real.exp (-q*t)*l t) ≤
      Real.exp (q*h)*(∑ i ∈ Finset.range k,
        Real.exp (-q*u (i+1))*(∫ t in u i..u (i+1),l t)) := by
  let w (t : ℝ) := Real.exp (-q*t)*l t
  have hwI (a b : ℝ) : IntervalIntegrable w volume a b :=
    (hlI a b).continuousOn_mul (by fun_prop)
  have hTail : (∫ t in (0:ℝ)..θ,w t)≤∫ t in (0:ℝ)..u k,w t := by
    have hNonneg : 0≤∫ t in θ..u k,w t :=
      intervalIntegral.integral_nonneg hStop (fun t _=>mul_nonneg (Real.exp_nonneg _) (hl t))
    linarith only [hNonneg,intervalIntegral.integral_add_adjacent_intervals (hwI 0 θ) (hwI θ (u k))]
  refine hTail.trans ?_
  have eSum := intervalIntegral.sum_integral_adjacent_intervals (a:=u) (n:=k) (fun i _=>hwI (u i) (u (i+1)))
  rw [hu0] at eSum
  rw [←eSum,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h0 : u i≤u (i+1) := hu (Nat.le_succ _)
  have hh' := hMesh i (Finset.mem_range.mp hi)
  have hI (z : ℝ) (hz : z ∈ Icc (u i) (u (i+1))) :
      w z≤(Real.exp (q*h)*Real.exp (-q*u (i+1)))*l z := by
    dsimp only [w]
    rw [←Real.exp_add]
    have hzL : 0 ≤ h-(u (i+1)-z) := by linarith [hz.1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hq hzL])) (hl z)
  have H := intervalIntegral.integral_mono_on h0 (hwI (u i) (u (i+1)))
    ((hlI (u i) (u (i+1))).const_mul _) hI
  rw [intervalIntegral.integral_const_mul,mul_assoc] at H
  exact H
