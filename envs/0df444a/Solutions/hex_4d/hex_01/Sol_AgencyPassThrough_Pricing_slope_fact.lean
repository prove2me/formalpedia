-- Prove2me | solution 1 for AgencyPassThrough.Pricing.slope_fact
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:10.353802+00:00
-- url     : https://prove2.me/submissions/e70563c7-84e0-4c63-9236-56046f805298

import Definitions.hex_21.hex_58.Def_AgencyPassThrough_Pricing_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open AgencyPassThrough.Pricing

theorem solution (q : ℝ → ℝ) (D : Set ℝ) (hq : DemandStanding q D)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    StrictMonoOn (fun p => p - lam q p - θ * lam q p * (1 - deriv (lam q) p)) D := by
  have hq2 : ContDiffOn ℝ 2 q D := hq.smooth.of_le (by norm_num)
  have hqd2 : ContDiffOn ℝ 2 (deriv q) D :=
    hq.smooth.deriv_of_isOpen hq.isOpen (by norm_num)
  have hL2 : ContDiffOn ℝ 2 (lam q) D := by
    change ContDiffOn ℝ 2 ((-q) / deriv q) D
    exact hq2.neg.div hqd2 (fun x hx => ne_of_lt (hq.A1 x hx))
  have hLd1 : ContDiffOn ℝ 1 (deriv (lam q)) D :=
    hL2.deriv_of_isOpen hq.isOpen (by norm_num)
  have hLD : DifferentiableOn ℝ (lam q) D :=
    hL2.differentiableOn (by norm_num)
  have hLprodD : DifferentiableOn ℝ
      (fun x => lam q x * (2 - deriv (lam q) x)) D :=
    hLD.mul ((differentiableOn_const (2 : ℝ)).sub hLd1.differentiableOn_one)
  have net_mono (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f D)
      (hf' : ∀ x ∈ D, deriv f x < 1) :
      StrictMonoOn (fun x => x - f x) D := by
    apply strictMonoOn_of_deriv_pos hq.ordConnected.convex
      (continuousOn_id.sub hf.continuousOn)
    intro x hx
    have hxD : x ∈ D := interior_subset hx
    have hfa : DifferentiableAt ℝ f x :=
      (hf x hxD).differentiableAt (hq.isOpen.mem_nhds hxD)
    have hd := ((hasDerivAt_id x).sub hfa.hasDerivAt).deriv
    change deriv (fun t : ℝ => t - f t) x = 1 - deriv f x at hd
    change 0 < deriv (fun t : ℝ => t - f t) x
    rw [hd]
    exact sub_pos.mpr (hf' x hxD)
  have hmono1 := net_mono (lam q) hLD hq.A3_lam
  have hmono2 := net_mono (fun x => lam q x * (2 - deriv (lam q) x))
    hLprodD hq.A3_lam2
  intro x hx y hy hxy
  have h1 := hmono1 hx hy hxy
  have h2 := hmono2 hx hy hxy
  by_cases hθ : θ = 0
  · simpa only [hθ, zero_mul, sub_zero] using h1
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ)
    have hmul1 := mul_le_mul_of_nonneg_left (le_of_lt h1) (sub_nonneg.mpr hθ1)
    have hmul2 := mul_lt_mul_of_pos_left h2 hθpos
    calc
      x - lam q x - θ * lam q x * (1 - deriv (lam q) x) =
          (1 - θ) * (x - lam q x) +
            θ * (x - lam q x * (2 - deriv (lam q) x)) := by ring
      _ < (1 - θ) * (y - lam q y) +
            θ * (y - lam q y * (2 - deriv (lam q) y)) :=
        add_lt_add_of_le_of_lt hmul1 hmul2
      _ = y - lam q y - θ * lam q y * (1 - deriv (lam q) y) := by ring
