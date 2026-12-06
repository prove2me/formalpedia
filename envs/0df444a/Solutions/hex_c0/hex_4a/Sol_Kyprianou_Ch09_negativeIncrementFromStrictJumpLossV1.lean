-- Prove2me | solution 1 for Kyprianou.Ch09.negativeIncrementFromStrictJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:49:11.874845+00:00
-- url     : https://prove2.me/submissions/b9ed4cfa-091a-4ebd-bc34-deaa40b5a650

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Filter Set
open scoped Topology NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ) (d J₁ J₂ : ℝ)
    (hstrict : J₂ < 2 * J₁)
    (hS : ∀ t, ∀ᵐ ω ∂P, 0 ≤ S t ω)
    (h₁ : ∀ t, Integrable (fun ω => Real.exp (-S t ω)) P ∧
      (∫ ω, Real.exp (-S t ω) ∂P) = Real.exp (-(t : ℝ) * J₁))
    (h₂ : ∀ t, Integrable (fun ω => Real.exp (-(2 * S t ω))) P ∧
      (∫ ω, Real.exp (-(2 * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J₂)) :
    ∃ t : ℝ≥0, 0 < t ∧ ¬ ∀ᵐ ω ∂P, S t ω ≤ d * (t : ℝ) := by
  let R := fun t : ℝ => (1 + Real.exp (-(t * d))) *
    (1 - Real.exp (-(t * J₁))) - (1 - Real.exp (-(t * J₂)))
  have hd (b : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(t * b))) (-b) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const b).neg.exp)
    simpa using h
  have hR : HasDerivAt R (2 * J₁ - J₂) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hd d)).mul
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hd J₁))
    convert h.sub ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hd J₂)) using 1 <;> first | rfl | (try simp [R]; ring)
    all_goals exact Or.inl trivial
  have h0 : R 0 = 0 := by simp [R]
  have hh : ∃ r : ℝ, 0 < r ∧ 0 < R r := by
    have h := hR.tendsto_slope_zero_right
    have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 <
        r⁻¹ * (R (0 + r) - R 0) := by
      simpa only [smul_eq_mul] using h.eventually (eventually_gt_nhds (sub_pos.mpr hstrict))
    have hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) :=
      (show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin)
    obtain ⟨r, hr, hp⟩ := (hm.and hv).exists
    have hr' : 0 < r := hr
    exact ⟨r, hr', by
      rw [zero_add, h0, sub_zero] at hp
      exact pos_of_mul_pos_right hp (inv_nonneg.mpr hr'.le)⟩
  obtain ⟨r, hro, hr⟩ := hh
  let t : ℝ≥0 := ⟨r,hro.le⟩
  refine ⟨t, hro, ?_⟩
  intro hb
  let c : ℝ := 1 + Real.exp (-(r * d))
  have hCompare : (fun ω => c * (1 - Real.exp (-S t ω))) ≤ᵐ[P]
      (fun ω => 1 - Real.exp (-(2 * S t ω))) := by
    filter_upwards [hS t, hb] with ω hnon hbd
    have hh : Real.exp (-(r * d)) ≤ Real.exp (-S t ω) := by
      apply Real.exp_le_exp.mpr
      change S t ω ≤ d * r at hbd
      exact neg_le_neg (by rwa [mul_comm r d])
    have hfac : 0 ≤ 1 - Real.exp (-S t ω) := by
      rw [sub_nonneg, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hnon)
    calc
      c * (1 - Real.exp (-S t ω)) ≤
          (1 + Real.exp (-S t ω)) * (1 - Real.exp (-S t ω)) :=
        mul_le_mul_of_nonneg_right (add_le_add_right hh 1) hfac
      _ = 1 - Real.exp (-(2 * S t ω)) := by
        have he : -(2 * S t ω) = -S t ω + -S t ω := by ring
        rw [he, Real.exp_add]
        ring
  have hi := integral_mono_ae (((integrable_const (1 : ℝ)).sub (h₁ t).1).const_mul c)
    ((integrable_const (1 : ℝ)).sub (h₂ t).1) hCompare
  rw [integral_const_mul] at hi
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (integrable_const _) (h₁ t).1,
    integral_sub (integrable_const _) (h₂ t).1, (h₁ t).2, (h₂ t).2] at hi
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  have hr' : 1 - Real.exp (-r * J₂) < c * (1 - Real.exp (-r * J₁)) := by
    exact sub_pos.mp (by simpa only [R, c, neg_mul] using hr)
  exact (not_lt_of_ge hi) hr' 
