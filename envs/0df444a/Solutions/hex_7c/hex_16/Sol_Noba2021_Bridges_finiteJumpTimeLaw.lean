-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpTimeLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:52:08.129559+00:00
-- url     : https://prove2.me/submissions/01a11dfc-c1e7-411f-9871-81f5839c7383

import Theorems.hex_a9.hex_86.Thm_Noba2021_Bridges_compoundPoissonLawDominates
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ≥0) :
    ∃ (J : Measure ℝ), IsProbabilityMeasure J ∧
      ∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)) := by
  let μ := (t:ℝ≥0∞) • ν
  letI : IsFiniteMeasure μ := ⟨by
    change (t:ℝ≥0∞)*ν univ<⊤
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)⟩
  obtain ⟨J,hJ,_,hExp⟩ := Noba2021.Bridges.compoundPoissonLawDominates μ
  refine ⟨J,hJ,fun ξ => ?_⟩
  let G (z : ℝ) := Complex.exp ((↑(ξ*z):ℂ)*Complex.I)
  have hG : Integrable G ν := by
    refine Integrable.of_bound (by unfold G; fun_prop) 1 ?_
    exact Eventually.of_forall (fun z => by unfold G; rw [Complex.norm_exp]; simp)
  have he : charFun μ ξ = (↑(t:ℝ):ℂ)*(∫ z, G z ∂ν) := by
    rw [charFun_apply_real]
    have H : (fun z : ℝ => Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I))=G := by
      funext z; simp [G,Complex.ofReal_mul]
    rw [H]
    change (∫ z, G z ∂((t:ℝ≥0∞) • ν))=_
    rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]
  have hμ : ((μ univ).toReal:ℂ) = (↑(t:ℝ):ℂ)*((ν univ).toReal:ℂ) := by
    change (((t:ℝ≥0∞)*ν univ).toReal:ℂ)=_
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,Complex.ofReal_mul]
  have hG' : (∫ z, G z-1 ∂ν)=(∫ z, G z ∂ν)-((ν univ).toReal:ℂ) := by
    have H := integral_sub hG (integrable_const (1:ℂ))
    change (∫ z, G z-1 ∂ν)=_ at H
    rw [H,integral_const,measureReal_def,Complex.real_smul,mul_one]
  rw [hExp,he,hμ]
  change Complex.exp _=Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, G z-1 ∂ν))
  rw [hG']
  congr 1
  ring
