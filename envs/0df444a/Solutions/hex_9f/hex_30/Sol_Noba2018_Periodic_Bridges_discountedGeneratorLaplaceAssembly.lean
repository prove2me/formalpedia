-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:59:53.429558+00:00
-- url     : https://prove2.me/submissions/dad9ad48-fccb-4be8-b32a-3a2b32b80d6d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (q θ : ℝ) (U : ℝ → ℝ) :
    let E (x : ℝ) := Real.exp (-(θ*x))
    let J := SpectrallyNegativeLevy.generatorIntegrand U
    let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
    IntegrableOn (fun x => E x*U x) (Ioi 0) →
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z →
    IntegrableOn (fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*(L.σ^2/2*iteratedDeriv 2 U x)) = (L.σ^2/2)*θ^2*Z →
    Integrable K ((volume.restrict (Ioi 0)).prod (L.ν.restrict (Iio 0))) →
    (∀ᵐ y ∂L.ν.restrict (Iio 0), (∫ x in Ioi (0 : ℝ), K (x,y)) = Z*B y) →
    IntegrableOn (fun x => E x*discountedGenerator L q U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*discountedGenerator L q U x) = (L.ψ θ-q)*Z := by
  dsimp only
  let E (x : ℝ) := Real.exp (-(θ*x))
  let J := SpectrallyNegativeLevy.generatorIntegrand U
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := L.ν.restrict (Iio 0)
  let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
  let Z := ∫ x in Ioi (0 : ℝ), E x*U x
  let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
  intro hU h1 h1E h2 h2E hK hFib
  change Integrable K (μ.prod ν) at hK
  change ∀ᵐ y ∂ν, (∫ x, K (x,y) ∂μ) = Z*B y at hFib
  have Kx (x : ℝ) : E x*(∫ y, J x y ∂ν) = ∫ y, K (x,y) ∂ν := by
    dsimp [K]
    rw [integral_const_mul]
  have KxI : IntegrableOn (fun x => E x*(∫ y, J x y ∂ν)) (Ioi 0) := by
    exact hK.integral_prod_left.congr (ae_of_all _ fun x => (Kx x).symm)
  have KxE : (∫ x in Ioi (0 : ℝ), E x*(∫ y, J x y ∂ν)) =
      Z*(∫ y, B y ∂ν) := by
    change (∫ x, E x*(∫ y, J x y ∂ν) ∂μ) = _
    simp_rw [Kx]
    rw [integral_integral hK,integral_prod_symm K hK,integral_congr_ae hFib,integral_const_mul]
  have H (x : ℝ) : E x*discountedGenerator L q U x =
      E x*(L.σ^2/2*iteratedDeriv 2 U x) +
        L.c*(E x*deriv U x) + E x*(∫ y, J x y ∂ν) - q*(E x*U x) := by
    dsimp [discountedGenerator,SpectrallyNegativeLevy.generator,ν,J]
    ring
  have h1i : IntegrableOn (fun x => L.c*(E x*deriv U x)) (Ioi 0) := h1.const_mul _
  have hUi : IntegrableOn (fun x => q*(E x*U x)) (Ioi 0) := hU.const_mul _
  have hEE := funext H
  change IntegrableOn (fun x => E x*discountedGenerator L q U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*discountedGenerator L q U x) = (L.ψ θ-q)*Z
  rw [hEE]
  refine ⟨((h2.add h1i).add KxI).sub hUi,?_⟩
  let f₂ := fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)
  let f₁ := fun x => L.c*(E x*deriv U x)
  let fJ := fun x => E x*(∫ y, J x y ∂ν)
  let f₀ := fun x => q*(E x*U x)
  have e21 : (∫ x, f₂ x+f₁ x ∂μ) = (∫ x, f₂ x ∂μ)+(∫ x, f₁ x ∂μ) := by
    simpa only [Pi.add_apply] using integral_add h2 h1i
  have e21J : (∫ x, f₂ x+f₁ x+fJ x ∂μ) =
      (∫ x, f₂ x+f₁ x ∂μ)+(∫ x, fJ x ∂μ) := by
    simpa only [Pi.add_apply] using integral_add (h2.add h1i) KxI
  have eAll : (∫ x, f₂ x+f₁ x+fJ x-f₀ x ∂μ) =
      (∫ x, f₂ x+f₁ x+fJ x ∂μ)-(∫ x, f₀ x ∂μ) := by
    simpa only [Pi.add_apply,Pi.sub_apply] using integral_sub ((h2.add h1i).add KxI) hUi
  change (∫ x, f₂ x+f₁ x+fJ x-f₀ x ∂μ) = (L.ψ θ-q)*Z
  rw [eAll,e21J,e21]
  change ((∫ x, f₂ x ∂μ) + (∫ x, L.c*(E x*deriv U x) ∂μ)) +
      (∫ x, fJ x ∂μ) - (∫ x, q*(E x*U x) ∂μ) = (L.ψ θ-q)*Z
  rw [integral_const_mul,integral_const_mul]
  change ((∫ x, f₂ x ∂μ) + L.c*(∫ x, E x*deriv U x ∂μ)) +
      (∫ x, fJ x ∂μ) - q*Z = (L.ψ θ-q)*Z
  rw [h2E,h1E,KxE]
  unfold SpectrallyNegativeLevy.ψ laplaceExponent
  change (L.σ^2/2)*θ^2*Z + L.c*(θ*Z)+Z*(∫ y, B y ∂ν)-q*Z =
    (L.c*θ+L.σ^2*θ^2/2+(∫ y,B y ∂ν)-q)*Z
  ring
