-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianSmallJumpExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:29.596026+00:00
-- url     : https://prove2.me/submissions/a3c66eb7-fc85-43bf-abaf-6eaf632a7b9f

import Mathlib

open Complex Asymptotics Filter
open scoped Topology BigOperators
noncomputable section

theorem solution (σ ξ : ℝ) :
    Tendsto (fun n : ℕ =>
      let ε : ℂ := ((1 / ((n:ℝ)+1) : ℝ) : ℂ)
      (σ : ℂ)^2 / ε^2 *
        (Complex.exp (-(ξ : ℂ)*Complex.I*ε)-1+(ξ : ℂ)*Complex.I*ε))
      atTop (𝓝 (-((σ : ℂ)^2*(ξ : ℂ)^2)/2)) := by
  let ε (n : ℕ) : ℂ := ((1 / ((n:ℝ)+1) : ℝ) : ℂ)
  let k := -(ξ : ℂ)*Complex.I
  let R (z : ℂ) := Complex.exp z-(1+z+z^2/2)
  have hR : R =o[𝓝 0] (fun z : ℂ => z^2) := by
    convert Complex.exp_sub_sum_range_succ_isLittleO_pow 2 using 1
    funext z
    simp [R,Finset.sum_range_succ,Nat.factorial]
  have hR' : Tendsto (fun z : ℂ => R z/z^2) (𝓝 0) (𝓝 0) :=
    (isLittleO_iff_tendsto (fun z h => by
      have hz : z = 0 := by simpa using h
      simp [R,hz])).mp hR
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0)))
  have hεn (n : ℕ) : ε n ≠ 0 := by
    have h : 0 < (1/((n:ℝ)+1) : ℝ) := by positivity
    simpa only [ε,Complex.ofReal_ne_zero] using h.ne'
  have hZ : Tendsto (fun n => k*ε n) atTop (𝓝 0) := by simpa only [mul_zero] using hε.const_mul k
  have h := ((hR'.comp hZ).const_add (1/2 : ℂ)).const_mul ((σ : ℂ)^2*k^2)
  have hIm : k^2 = -((ξ : ℂ)^2) := by
    dsimp only [k]
    rw [mul_pow,neg_sq,Complex.I_sq,mul_neg,mul_one]
  have hTarget : ((σ : ℂ)^2*k^2)*(1/2+0) = -((σ : ℂ)^2*(ξ : ℂ)^2)/2 := by
    rw [hIm]
    ring
  rw [hTarget] at h
  by_cases hk : k = 0
  · have hxi : ξ = 0 := by
      have ht : (ξ : ℂ) = 0 := by simpa only [k,mul_eq_zero,neg_eq_zero,Complex.I_ne_zero,or_false] using hk
      exact Complex.ofReal_eq_zero.mp ht
    simp [hxi]
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  change _ = (σ : ℂ)^2/(ε n)^2 * (Complex.exp (k*ε n)-1+(ξ : ℂ)*Complex.I*ε n)
  dsimp only [R]
  field_simp [hk,hεn n]
  dsimp only [k]
  ring
