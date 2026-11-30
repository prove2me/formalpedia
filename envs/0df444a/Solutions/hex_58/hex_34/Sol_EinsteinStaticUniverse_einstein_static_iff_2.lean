-- Prove2me | solution 2 for EinsteinStaticUniverse.einstein_static_iff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:51:06.356693+00:00
-- url     : https://prove2.me/submissions/1bfd74c2-0628-4017-bb42-4bbfadeeffdb

import Mathlib
import Definitions.hex_27.hex_f7.Def_EinsteinStaticUniverse_model
import Theorems.hex_b3.hex_f7.Thm_Cosmology_FLRW_einsteinTensor_ofCosmology_iff_friedmann

open GeneralRelativity Cosmology Cosmology.FLRW EinsteinStaticUniverse

private noncomputable def geometryAt (k : ℝ) : SpatialGeometry :=
  if hk : 0 < k then
    .Spherical (-(Real.sqrt k)⁻¹) (neg_neg_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hk)))
  else if hk' : k < 0 then
    .Saddle ((Real.sqrt (-k))⁻¹) (inv_pos.mpr (Real.sqrt_pos.2 (neg_pos.mpr hk')))
  else .Flat

private theorem curvature_geometryAt (k : ℝ) : (geometryAt k).curvature = k := by
  unfold geometryAt
  split
  · rename_i hk
    change 1 / (-(Real.sqrt k)⁻¹) ^ 2 = k
    rw [neg_sq, inv_pow, Real.sq_sqrt hk.le, div_inv_eq_mul, one_mul]
  · rename_i hk
    split
    · rename_i hn
      change -1 / ((Real.sqrt (-k))⁻¹) ^ 2 = k
      rw [inv_pow, Real.sq_sqrt (neg_pos.mpr hn).le, div_inv_eq_mul]
      ring
    · rename_i hn
      change 0 = k
      linarith

private theorem time_deriv_constant (a : ℝ) :
    Time.deriv (fun _ : Time => a) = fun _ => 0 := by
  funext t
  simp [Time.deriv]

theorem solution (G Λ k ρ₀ a₀ aE : ℝ) (haE : 0 < aE) :
    (FriedmannI G Λ k ρ₀ a₀ (fun _ => aE) Set.univ ∧
        FriedmannII G Λ ρ₀ a₀ (fun _ => aE) Set.univ) ↔
      (Λ = 4 * Real.pi * G * dustDensity ρ₀ a₀ aE ∧ k = Λ * aE ^ 2) := by
  let ρ := G * dustDensity ρ₀ a₀ aE
  let scalar (lam σ : ℝ) :=
    (0 = (8 * Real.pi / 3) * σ - k / aE ^ 2 + lam / 3) ∧
    (0 = -(4 * Real.pi / 3) * σ + lam / 3)
  have hscalar : (FriedmannI G Λ k ρ₀ a₀ (fun _ => aE) Set.univ ∧
      FriedmannII G Λ ρ₀ a₀ (fun _ => aE) Set.univ) ↔ scalar Λ ρ := by
    simp [FriedmannI, FriedmannGeneral, FriedmannII, accel, scalar]
    have h₁ : ((8 * Real.pi / 3) * ρ - k / aE ^ 2 + Λ / 3) * aE ^ 2 =
        (8 * Real.pi * G / 3) * dustDensity ρ₀ a₀ aE * aE ^ 2 - k + Λ / 3 * aE ^ 2 := by
      dsimp [ρ]
      field_simp [haE.ne'] <;> ring
    have h₂ : (-(4 * Real.pi / 3) * ρ + Λ / 3) * aE =
        -(4 * Real.pi * G / 3 * dustDensity ρ₀ a₀ aE * aE) + Λ / 3 * aE := by
      dsimp [ρ]
      ring
    rw [← h₁, ← h₂]
    simp [haE.ne', eq_comm]
  rw [hscalar]
  let speed : SpeedOfLight := ⟨1, zero_lt_one⟩
  let gravity : GravitationalConstant := ⟨1, zero_lt_one⟩
  have hspeed : (speed : ℝ) = 1 := rfl
  let model : Cosmology.FLRW := {
    I := Set.univ
    isOpen_I := isOpen_univ
    ordConnected_I := Set.ordConnected_univ
    a := fun _ => aE
    a_pos := fun _ _ => haE
    differentiableOn_a := differentiableOn_const aE
    differentiableOn_deriv_a := by
      rw [time_deriv_constant]
      exact differentiableOn_const (0 : ℝ)
    geometry := geometryAt k
  }
  let t : Time := ⟨0⟩
  let r : ℝ := if k = 1 then 2 else 1
  let x : Fin 4 → ℝ := ![0, r, Real.pi / 2, 0]
  have hx : x 0 = (speed : ℝ) * t.val := by simp [x, t, hspeed]
  have hr : x 1 ≠ 0 := by by_cases hk : k = 1 <;> norm_num [x, r, hk]
  have hkr : 1 - model.geometry.curvature * (x 1) ^ 2 ≠ 0 := by
    by_cases hk : k = 1
    · norm_num [model, curvature_geometryAt, x, r, hk]
    · simpa [model, curvature_geometryAt, x, r, hk, sub_ne_zero] using Ne.symm hk
  have hsin : Real.sin (x 2) ≠ 0 := by simp [x, Real.sin_pi_div_two]
  let metricModel := FLRWSpacetime.ofCosmology speed model
  let fieldEq (lam σ : ℝ) := ∀ i j,
    metricModel.toCoordinateMetric.einsteinTensor x i j + lam * metricModel.metric x i j =
      8 * Real.pi * perfectFluidStressEnergy speed σ 0 (metricModel.metric x) i j
  have bridge (lam σ : ℝ) : fieldEq lam σ ↔ scalar lam σ := by
    have h := Cosmology.FLRW.einsteinTensor_ofCosmology_iff_friedmann speed model
      ⟨fun _ => σ, fun _ => 0⟩ lam gravity (t := t) (by simp [model]) x hx hr hkr hsin
    simpa [fieldEq, scalar, metricModel, model, gravity, hspeed, curvature_geometryAt,
      FriedmannEquation.FirstOrderFriedmann, FriedmannEquation.SecondOrderFriedmann,
      time_deriv_constant] using h
  have g00 : metricModel.metric x 0 0 = -1 := by norm_num [FLRWSpacetime.metric]
  have g11 : metricModel.metric x 1 1 ≠ 0 := by
    have hval : metricModel.metric x 1 1 = aE ^ 2 / (1 - model.geometry.curvature * (x 1) ^ 2) := by
      norm_num [metricModel, FLRWSpacetime.metric, FLRWSpacetime.ofCosmology, flrwScaleFactorOfReal, model]
    rw [hval]
    exact div_ne_zero (pow_ne_zero 2 haE.ne') hkr
  have stress00 (σ : ℝ) : perfectFluidStressEnergy speed σ 0 (metricModel.metric x) 0 0 = σ := by
    norm_num [perfectFluidStressEnergy, hspeed]
  have stress11 (σ : ℝ) : perfectFluidStressEnergy speed σ 0 (metricModel.metric x) 1 1 = 0 := by
    norm_num [perfectFluidStressEnergy]
  let lambdaRef := k / aE ^ 2
  let σref := lambdaRef / (4 * Real.pi)
  have pi4_ne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have refDensity : (4 * Real.pi) * σref = lambdaRef := by
    dsimp [σref]
    field_simp [pi4_ne]
  have refScalar : scalar lambdaRef σref := by
    change (0 = (8 * Real.pi / 3) * σref - lambdaRef + lambdaRef / 3) ∧
      (0 = -(4 * Real.pi / 3) * σref + lambdaRef / 3)
    constructor <;> nlinarith only [refDensity]
  have refField := (bridge lambdaRef σref).2 refScalar
  constructor
  · intro input
    have currentField := (bridge Λ ρ).2 input
    have spatial := currentField 1 1
    have spatialRef := refField 1 1
    rw [stress11] at spatial spatialRef
    have hg : (Λ - lambdaRef) * metricModel.metric x 1 1 = 0 := by
      linear_combination spatial - spatialRef
    have hLambda : Λ = lambdaRef := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right g11)
    have time := currentField 0 0
    have timeRef := refField 0 0
    rw [stress00, g00, hLambda] at time
    rw [stress00, g00] at timeRef
    have hσ : ρ = σref := by
      apply mul_left_cancel₀ (show (8 * Real.pi : ℝ) ≠ 0 by positivity)
      linear_combination timeRef - time
    refine ⟨?_, ?_⟩
    · calc
        Λ = 4 * Real.pi * ρ := by rw [hLambda, hσ, refDensity]
        _ = _ := by dsimp [ρ]; ring
    · rw [hLambda]
      exact (div_mul_cancel₀ k (pow_ne_zero 2 haE.ne')).symm
  · rintro ⟨hl, hk⟩
    have hLambda : Λ = lambdaRef := by dsimp [lambdaRef]; rw [hk, mul_div_cancel_right₀ _ (pow_ne_zero 2 haE.ne')]
    have hσ : ρ = σref := by
      apply mul_left_cancel₀ pi4_ne
      rw [refDensity, ← hLambda, hl]
      dsimp [ρ]
      ring
    rw [hLambda, hσ]
    exact refScalar
