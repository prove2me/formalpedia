-- Prove2me | solution 1 for MindUploadingTheory.eligibility_trace_difference
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:38:56.25938+00:00
-- url     : https://prove2.me/submissions/7ac8434f-a4ed-4731-85b3-5c0e8c28fc2e

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory

theorem solution
    (τ T : ℝ) (hτ : 0 < τ) (hT : 0 ≤ T)
    (e₁ e₂ ψ : ℝ → ℝ)
    (he₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₁ (-e₁ t / τ + ψ t) t)
    (he₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₂ (-e₂ t / τ + ψ t) t) :
    ∀ t ∈ Set.Icc 0 T,
      e₁ t - e₂ t = (e₁ 0 - e₂ 0) * Real.exp (-t / τ) := by
  intro t ht
  let G := fun s => (e₁ s - e₂ s) * Real.exp (s / τ)
  have hG : ∀ s ∈ Set.uIcc 0 t, HasDerivAt G 0 s := by
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hd := (he₁ s hsT).sub (he₂ s hsT)
    apply (hd.mul ((hasDerivAt_id' s).div_const τ).exp).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun _ => (0 : ℝ)) hG intervalIntegrable_const
  have hsame : G t = G 0 := sub_eq_zero.mp (by simpa using hconst.symm)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa [G] using hsame
