-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:34:20.343385+00:00
-- url     : https://prove2.me/submissions/471ccb0a-d25f-4602-974c-041c5243920f

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Complex Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A zero-physical-drift bounded-variation triplet has an integrable uncompensated exponent. -/
theorem solution (b : Real) (nu : Measure Real)
    (hnu : IsLevyMeasure nu)
    (hBV : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hD : b = ∫ x in Ioo (-1 : Real) 1, x ∂nu) (q : Real) :
    Integrable (fun x : Real => Complex.exp (I * ((q*x : Real) : Complex)) - 1) nu ∧
    Kyprianou.Ch01.levyTripleExponent ⟨b,0,nu,hnu⟩ q =
      ∫ x, (Complex.exp (I * ((q*x : Real) : Complex)) - 1) ∂nu := by
  have hint := Kyprianou.Ch05.bvMinAbsIntegrableV1 nu hnu hBV
  let l : Real → Real := (Ioo (-1 : Real) 1).indicator id
  have hl : Integrable l nu := by
    apply hint.mono'
    · exact (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable
    · filter_upwards with x
      by_cases hx : x ∈ Ioo (-1 : Real) 1
      · have hx' : |x| < 1 := abs_lt.mpr hx
        simp [l,indicator_of_mem hx,Real.norm_eq_abs,min_eq_right hx'.le]
      · simp [l,indicator_of_notMem hx,le_min]
  have hc := ProbabilityTheory.integrable_levyCompensatedIntegrand hnu q
  have hlc : Integrable (fun x => (l x : Complex) * (q : Complex) * I) nu :=
    (hl.ofReal.mul_const (q : Complex)).mul_const I
  have heq : (fun x : Real => Complex.exp (I * ((q*x : Real) : Complex)) - 1) =
      (fun x => ProbabilityTheory.levyCompensatedIntegrand q x + (l x : Complex) * (q : Complex) * I) := by
    funext x
    have he : I * ((q*x : Real) : Complex) = (x : Complex) * (q : Complex) * I := by
      push_cast
      ring
    rw [he]
    by_cases hx : x ∈ Ioo (-1 : Real) 1
    · have hx' : |x| < 1 := abs_lt.mpr hx
      simp [ProbabilityTheory.levyCompensatedIntegrand,l,indicator_of_mem hx,hx']
    · have hx' : ¬ |x| < 1 := fun h => hx (abs_lt.mp h)
      simp [ProbabilityTheory.levyCompensatedIntegrand,l,indicator_of_notMem hx,hx']
  refine ⟨heq ▸ hc.add hlc,?_⟩
  have hsum := congrArg (fun f : Real → Complex => ∫ x, f x ∂nu) heq
  rw [integral_add hc hlc,integral_mul_const,integral_mul_const,integral_complex_ofReal] at hsum
  have hli : ∫ x, l x ∂nu = ∫ x in Ioo (-1 : Real) 1, x ∂nu :=
    integral_indicator measurableSet_Ioo
  rw [hli] at hsum
  rw [Kyprianou.Ch01.levyTripleExponent,hsum]
  simp only [NNReal.coe_zero, zero_mul, zero_div, Complex.ofReal_zero, sub_zero]
  rw [hD]
  push_cast
  ring
