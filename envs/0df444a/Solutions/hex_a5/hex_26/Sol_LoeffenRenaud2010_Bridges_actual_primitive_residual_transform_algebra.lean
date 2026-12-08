-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_primitive_residual_transform_algebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:55:53.547179+00:00
-- url     : https://prove2.me/submissions/cfafe1f1-7f14-46d2-8fa3-517805797eb0

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ W0 : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ)
    (hb : X.σ ^ 2 * W0 = 0)
    (f W D J : ℝ → ℝ)
    (hder : ∀ x > 0, deriv f x = W x ∧ iteratedDeriv 2 f x = D x)
    (hjump : ∀ x > 0, (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂X.ν) = J x) :
    let E := fun x => Real.exp (-(θ*x))
    let A := (X.ψ θ - q)⁻¹
    IntegrableOn (fun x => E x * f x) (Ioi 0) →
    IntegrableOn (fun x => E x * W x) (Ioi 0) →
    IntegrableOn (fun x => E x * D x) (Ioi 0) →
    IntegrableOn (fun x => E x * J x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x * f x) = A / θ →
    (∫ x in Ioi (0 : ℝ), E x * W x) = A →
    (∫ x in Ioi (0 : ℝ), E x * D x) = θ*A-W0 →
    (∫ x in Ioi (0 : ℝ), E x * J x) =
      (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y ∂X.ν)*(A/θ) →
    IntegrableOn (fun x => E x * (X.generator f x-q*f x)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), E x * (X.generator f x-q*f x)) = 1/θ := by
  dsimp only
  intro hi hW hD hJ hfi hWi hDi hJi
  let E := fun x => Real.exp (-(θ*x))
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have he : (fun x => E x * (X.generator f x-q*f x)) =ᵐ[μ]
      (fun x => (X.σ^2/2 * (E x*D x) + X.c * (E x*W x)) + E x*J x - q*(E x*f x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    unfold SpectrallyNegativeLevy.generator
    rw [(hder x hx).1, (hder x hx).2, hjump x hx]
    ring
  change Integrable (fun x => E x * (X.generator f x-q*f x)) μ ∧ _
  refine ⟨(((hD.const_mul _).add (hW.const_mul _)).add hJ |>.sub (hi.const_mul _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hi' : Integrable (fun x => q*(E x*f x)) μ := hi.const_mul q
  have hD' : Integrable (fun x => X.σ^2/2*(E x*D x)) μ := hD.const_mul (X.σ^2/2)
  have hW' : Integrable (fun x => X.c*(E x*W x)) μ := hW.const_mul X.c
  have hJ' : Integrable (fun x => E x*J x) μ := hJ
  have hadd₁ := integral_add hD' hW'
  have hadd₂ := integral_add (hD'.add hW') hJ'
  have hsub := integral_sub ((hD'.add hW').add hJ') hi'
  simp only [Pi.add_apply, Pi.sub_apply] at hadd₁ hadd₂ hsub
  rw [hsub,hadd₂,hadd₁]
  simp only [integral_const_mul, E, μ]
  rw [hDi,hWi,hJi,hfi]
  let B := ∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y ∂X.ν
  have hp : X.ψ θ = X.c*θ + X.σ^2*θ^2/2+B := rfl
  change X.σ^2/2 * (θ*(X.ψ θ-q)⁻¹-W0) + X.c*(X.ψ θ-q)⁻¹ +
    B*((X.ψ θ-q)⁻¹/θ)-q*((X.ψ θ-q)⁻¹/θ) = 1/θ
  have hboundary : X.σ^2/2*W0 = 0 := by linear_combination hb/2
  calc
    _ = ((X.c*θ+X.σ^2*θ^2/2+B-q)*(X.ψ θ-q)⁻¹)/θ-X.σ^2/2*W0 := by
      field_simp [hθ.ne']; ring
    _ = 1/θ := by rw [← hp, mul_inv_cancel₀ (sub_ne_zero.mpr hqθ.ne'), hboundary, sub_zero]
