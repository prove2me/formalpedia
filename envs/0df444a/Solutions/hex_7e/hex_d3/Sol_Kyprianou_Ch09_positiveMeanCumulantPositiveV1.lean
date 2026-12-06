-- Prove2me | solution 1 for Kyprianou.Ch09.positiveMeanCumulantPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:26:33.189684+00:00
-- url     : https://prove2.me/submissions/269280e7-c857-4036-9d59-1e4f08c0c831

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory
set_option autoImplicit false

/-- A finite positive mean makes the real cumulant strictly positive at each
positive parameter in its moment domain. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (ψ : ℝ → ℝ)
    (hI : Integrable Y P) (hpos : 0 < ∫ w, Y w ∂P)
    (hM : ∀ θ : ℝ, 0 ≤ θ →
      Integrable (fun w => Real.exp (θ * Y w)) P ∧
        (∫ w, Real.exp (θ * Y w) ∂P) = Real.exp (ψ θ)) :
    ψ 0 = 0 ∧ ∀ θ : ℝ, 0 < θ → 0 < ψ θ := by
  constructor
  · apply Real.exp_injective
    simpa using (hM 0 le_rfl).2.symm
  · intro θ hθ
    have hiθ : Integrable (fun w => θ * Y w) P := hI.const_mul θ
    have hic : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
    have hc : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by simp
    have hle : (∫ w, (θ * Y w + 1) ∂P) ≤
        ∫ w, Real.exp (θ * Y w) ∂P :=
      integral_mono_ae (hiθ.add hic) (hM θ hθ.le).1
        (Filter.Eventually.of_forall (fun w => Real.add_one_le_exp (θ * Y w)))
    rw [integral_add hiθ hic, integral_const_mul, hc, (hM θ hθ.le).2] at hle
    have hstrict := (lt_add_of_pos_left (1 : ℝ) (mul_pos hθ hpos)).trans_le hle
    exact Real.exp_lt_exp.mp (by simpa using hstrict)
