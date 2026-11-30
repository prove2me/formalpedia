-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tripletToPublished
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:49:26.70278+00:00
-- url     : https://prove2.me/submissions/4fdc1c96-381c-4299-bc2c-943338527148

import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_52.hex_c8.Thm_ProbabilityTheory_levyCompensatedIntegrand_def
import Mathlib.Tactic.Ring
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct the published real triplet from the exact Chapter 6 measure conditions, and transport its Fourier marginal law to the Chapter 1 signed exponent. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hmeas : ∀ t, Measurable (X t))
    (h : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu) :
    ∃ T : ProbabilityTheory.LevyKhintchineTriple,
      T.drift = b ∧ T.gaussianVariance = sigma2 ∧ T.levyMeasure = nu ∧
      ∀ (t : NNReal) (xi : ℝ), charFun (P.map (X t)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
  let T : ProbabilityTheory.LevyKhintchineTriple :=
    ⟨b,sigma2,nu,ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff.mpr ⟨h.1,h.2.1⟩⟩
  refine ⟨T,rfl,rfl,rfl,?_⟩
  intro t xi
  rw [charFun_apply_real, integral_map (hmeas t).aemeasurable (by fun_prop)]
  have h1 : (fun w => Complex.exp ((xi : ℂ) * (X t w : ℂ) * Complex.I)) =
      fun w => Complex.exp (Complex.I * (↑(xi * X t w) : ℂ)) := by
    funext w
    push_cast
    congr 1
    ring
  rw [h1,h.2.2.2 t xi]
  unfold Kyprianou.Ch01.levyTripleExponent
  have h2 : (fun x : ℝ => ProbabilityTheory.levyCompensatedIntegrand xi x) =
      fun x => Complex.exp (Complex.I * (↑(xi * x) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * (↑(xi*x) : ℂ) else 0) := by
    funext x
    rw [ProbabilityTheory.levyCompensatedIntegrand_def]
    push_cast
    split_ifs <;> simp <;> congr 1 <;> ring
  dsimp only [T]
  rw [h2]
