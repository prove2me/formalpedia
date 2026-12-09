-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorCommutesPositiveShiftAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:25.388902+00:00
-- url     : https://prove2.me/submissions/08190680-e35c-4a7c-9c88-32c4c39c29f7

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F ρ : ℝ → ℝ) (ε x : ℝ) :
    let V := (volume : Measure ℝ).restrict (Ioo 0 ε)
    let μ := L.ν.restrict (Iio (0:ℝ))
    let A (g : ℝ → ℝ) (y : ℝ) := ∫ t, ρ t*g (y+t) ∂V
    let J (g : ℝ → ℝ) (y z : ℝ) := SpectrallyNegativeLevy.generatorIntegrand g y z
    (∀ y, Integrable (fun t => ρ t*F (y+t)) V) →
    Integrable (fun t => ρ t*deriv F (x+t)) V →
    Integrable (fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (x+t))) V →
    Integrable (fun z : ℝ × ℝ => ρ z.2*J F (x+z.2) z.1) (μ.prod V) →
    SFinite μ →
    deriv (A F) x = A (deriv F) x →
    L.σ^2/2*iteratedDeriv 2 (A F) x = A (fun y => L.σ^2/2*iteratedDeriv 2 F y) x →
    L.generator (A F) x = A (L.generator F) x := by
  dsimp only
  intro hF hD hG hJ hμ hDA hGA
  let V := (volume : Measure ℝ).restrict (Ioo 0 ε)
  let μ := L.ν.restrict (Iio (0:ℝ))
  let A (g : ℝ → ℝ) (y : ℝ) := ∫ t, ρ t*g (y+t) ∂V
  let J (g : ℝ → ℝ) (y z : ℝ) := SpectrallyNegativeLevy.generatorIntegrand g y z
  let K (z : ℝ × ℝ) := ρ z.2*J F (x+z.2) z.1
  letI : SFinite μ := hμ
  letI : IsFiniteMeasure V := ⟨by
    change (volume.restrict (Ioo 0 ε : Set ℝ)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have he (z : ℝ) : J (A F) x z = ∫ t, ρ t*J F (x+t) z ∂V := by
    let c := z*(Ioo (-1:ℝ) 1).indicator 1 z
    have hc : (fun t => ρ t*J F (x+t) z) =
        (fun t => (ρ t*F ((x+z)+t)-ρ t*F (x+t))-(ρ t*deriv F (x+t))*c) := by
      funext t
      have harg : x+t+z=(x+z)+t := by ring
      dsimp [J,SpectrallyNegativeLevy.generatorIntegrand,c]
      rw [harg]
      ring
    rw [hc]
    have hF' (y : ℝ) : Integrable (fun t => ρ t*F (y+t)) V := hF y
    have hE := integral_sub (μ := V)
      (f := fun t => ρ t*F ((x+z)+t)-ρ t*F (x+t))
      (g := fun t => (ρ t*deriv F (x+t))*c)
      ((hF' (x+z)).sub (hF' x)) (hD.mul_const c)
    change (∫ t, (ρ t*F ((x+z)+t)-ρ t*F (x+t))-(ρ t*deriv F (x+t))*c ∂V) = _ at hE
    rw [hE,integral_sub (hF' (x+z)) (hF' x),integral_mul_const]
    change J (A F) x z = A F (x+z)-A F x-A (deriv F) x*c
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    rw [show deriv (A F) x = A (deriv F) x from hDA]
    dsimp [c]
    ring
  have hψ : (∫ z, J (A F) x z ∂μ) = ∫ t, ρ t*(∫ z, J F (x+t) z ∂μ) ∂V := by
    simp_rw [he]
    change (∫ z, ∫ t, K (z,t) ∂V ∂μ) = _
    rw [← integral_prod K hJ,integral_prod_symm K hJ]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change (∫ z, ρ t*J F (x+t) z ∂μ) = _
    rw [integral_const_mul]
  have hiK : Integrable (fun t => ρ t*(∫ z, J F (x+t) z ∂μ)) V := by
    have hK := hJ.swap.integral_prod_left
    change Integrable (fun t => ∫ z, ρ t*J F (x+t) z ∂μ) V at hK
    simp_rw [integral_const_mul] at hK
    exact hK
  have hiD : Integrable (fun t => ρ t*(L.c*deriv F (x+t))) V := by
    have H := hD.const_mul L.c
    convert H using 1
    ext t
    ring
  have hI : (fun t => ρ t*(L.generator F (x+t))) =
      fun t => (ρ t*(L.σ^2/2*iteratedDeriv 2 F (x+t)) + ρ t*(L.c*deriv F (x+t))) +
        ρ t*(∫ z, J F (x+t) z ∂μ) := by
    funext t
    unfold SpectrallyNegativeLevy.generator J μ
    ring
  have hc : (∫ t, ρ t*(L.c*deriv F (x+t)) ∂V) = L.c*A (deriv F) x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by ring)
  change L.generator (A F) x = ∫ t, ρ t*(L.generator F (x+t)) ∂V
  rw [hI]
  have hG' : Integrable (fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (x+t))) V := hG
  have H := integral_add (μ := V)
    (f := fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (x+t)) + ρ t*(L.c*deriv F (x+t)))
    (g := fun t => ρ t*(∫ z, J F (x+t) z ∂μ)) (hG'.add hiD) hiK
  change (∫ t, _ + _ + _ ∂V) = _ at H
  rw [H,integral_add hG' hiD,hc,← hψ]
  unfold SpectrallyNegativeLevy.generator
  change _ + _ + (∫ z, J (A F) x z ∂μ) = _ + _ + _
  rw [show deriv (A F) x = A (deriv F) x from hDA,
    show L.σ^2/2*iteratedDeriv 2 (A F) x = A (fun y => L.σ^2/2*iteratedDeriv 2 F y) x from hGA]
