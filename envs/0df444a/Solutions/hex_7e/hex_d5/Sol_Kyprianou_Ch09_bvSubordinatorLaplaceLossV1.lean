-- Prove2me | solution 1 for Kyprianou.Ch09.bvSubordinatorLaplaceLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:27:17.253879+00:00
-- url     : https://prove2.me/submissions/01874906-017e-4e70-8b8f-252be026ced5

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (Jm : Measure ℝ)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S Jm) :
    let J := fun θ : ℝ => ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ S t ω) ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ t : ℝ≥0,
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J θ)) := by
  dsimp only
  obtain ⟨_,_,hX,hrep,hS,hψ⟩ := hBV
  have hnon (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ S t ω := by
    filter_upwards [hS] with ω ⟨h0,hmono⟩
    simpa only [h0] using hmono 0 t zero_le
  have hLap (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ≥0) :
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) =
        Real.exp (-(t : ℝ) * (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm)) := by
    let c := Real.exp (-θ * (d * (t : ℝ)))
    have he : (fun ω => c * Real.exp (θ * X t ω)) =ᵐ[P]
        (fun ω => Real.exp (-(θ * S t ω))) := by
      filter_upwards [hrep] with ω hω
      dsimp [c]
      rw [← Real.exp_add, hω t]
      congr 1
      ring
    refine ⟨((hX θ hθ t).1.const_mul c).congr he,?_⟩
    rw [← integral_congr_ae he, integral_const_mul, (hX θ hθ t).2, hψ θ hθ]
    dsimp [c]
    rw [← Real.exp_add]
    congr 1
    ring
  exact ⟨hnon,hLap⟩
