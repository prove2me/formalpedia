-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expWeightedScalePrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:23.542017+00:00
-- url     : https://prove2.me/submissions/5decb2bb-59e3-43fb-95c4-21e0e57aec25

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hroot : L.ψ (phi L (p+q)) = p+q) :
    let θ := phi L (p+q)
    let U := Noba2018.Periodic.Wbar W
    let C (x : ℝ) := ∫ u in Ioo (0 : ℝ) x, Real.exp (θ*u) * U (x-u)
    ∀ x : ℝ, parisianScale L p q W x = Real.exp (θ*x)-p*(U x+θ*C x) := by
  dsimp only
  let θ := phi L (p+q)
  let U := Noba2018.Periodic.Wbar W
  let C (x : ℝ) := ∫ u in Ioo (0 : ℝ) x, Real.exp (θ*u) * U (x-u)
  intro x
  change _ = Real.exp (θ*x)-p*(U x+θ*C x)
  obtain ⟨hc,hd,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives W
    hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  by_cases hx : 0 ≤ x
  · let E (y : ℝ) := Real.exp (θ*(x-y))
    let E' (y : ℝ) := -θ * E y
    have hE (y : ℝ) : HasDerivAt E (E' y) y := by
      have h := (((hasDerivAt_id y).const_sub x).const_mul θ).exp
      simpa only [one_mul, mul_neg, mul_one, neg_mul, id_eq, E, E', mul_comm (Real.exp _) θ] using h
    have hC : C x = ∫ y in (0 : ℝ)..x, E y*U y := by
      unfold C
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
      have hflip := intervalIntegral.integral_comp_sub_left (f := fun y => E y*U y)
        (a := 0) (b := x) x
      simp only [sub_self, sub_zero, E] at hflip
      convert hflip using 2
      funext y
      congr 2
      ring
    have hWc : ContinuousOn W [[(0 : ℝ), x]] := by
      rw [uIcc_of_le hx]
      exact hW.2.2.1.mono fun _ hy => hy.1
    have hE'c : Continuous E' := continuous_const.mul (by fun_prop)
    have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := x)
      (fun y hy => (hE y).continuousAt.continuousWithinAt)
      hc.continuousOn (fun y _ => hE y)
      (fun y hy => hd y (ne_of_gt (by simpa [min_eq_left hx] using hy.1)))
      (hE'c.intervalIntegrable 0 x) hWc.intervalIntegrable
    have hE0 : E x = 1 := by simp [E]
    have hU0 : U 0 = 0 := by simp [U, Noba2018.Periodic.Wbar]
    change (∫ y in (0 : ℝ)..x, E y*W y) =
      E x*U x-E 0*U 0-(∫ y in (0 : ℝ)..x, E' y*U y) at hParts
    simp only [hE0,hU0,one_mul,mul_zero,sub_zero,E',mul_assoc,
      intervalIntegral.integral_const_mul] at hParts
    rw [← hC] at hParts
    have hθ : L.ψ θ = p+q := hroot
    simp only [parisianScale, secondScale, if_pos hx,
      AvramDividend.Penalty2015.exponentialScale, if_neg (not_lt.mpr hx)]
    change Real.exp (θ*x)+(q-L.ψ θ)*(∫ y in (0 : ℝ)..x, E y*W y) = _
    rw [hParts,hθ]
    ring
  · have hx' : x < 0 := lt_of_not_ge hx
    have hInt : (∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) = 0 := by
      calc
        (∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) = ∫ _y in (0 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_uIoo
          intro y hy
          have hy' : y < 0 := by
            rw [uIoo_of_ge hx'.le] at hy
            exact hy.2
          simp [hW.1 y hy']
        _ = 0 := intervalIntegral.integral_zero
    have hU : U x = 0 :=
      (Noba2018.Periodic.Bridges.scalePrimitiveCausal W hW.1 hW.2.1 hW.2.2.2.1).2.2.1 x hx'
    have hC : C x = 0 := by simp [C, Ioo_eq_empty_of_le hx'.le]
    simp only [parisianScale, secondScale, if_neg hx]
    change Real.exp (θ*x) * (1-(L.ψ θ-q)*(∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y)) = _
    rw [hInt,hU,hC]
    ring
