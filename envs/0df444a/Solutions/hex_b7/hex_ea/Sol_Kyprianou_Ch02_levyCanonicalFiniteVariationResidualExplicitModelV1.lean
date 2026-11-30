-- Prove2me | solution 1 for Kyprianou.Ch02.levyCanonicalFiniteVariationResidualExplicitModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T23:48:01.519738+00:00
-- url     : https://prove2.me/submissions/ade6987b-1797-42a1-9ba8-c6c673d6ede5

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_34.hex_d0.Def_LeanLevy_RandomMeasure_LevyJumpPath
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_70.hex_26.Thm_ProbabilityTheory_isLevyProcess_levyJumpPath
import Theorems.hex_62.hex_1e.Thm_ProbabilityTheory_charFun_map_levyJumpPath
import Theorems.hex_67.hex_49.Thm_ProbabilityTheory_LevyKhintchineTriple_exponent_def
import Theorems.hex_ae.hex_a5.Thm_Kyprianou_Ch02_levyPoissonPathFiniteVariationResidualV1
open MeasureTheory ProbabilityTheory Complex Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Canonical Poisson model, keeping the characteristic exponent explicit. -/
theorem solution
    (a : ℝ) (levyMeasure : Measure ℝ)
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (hfin : Integrable (fun x : ℝ => min (1 : ℝ) |x|) levyMeasure) :
    ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := mΛ
      ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ) (d : ℝ),
        IsProbabilityMeasure Q ∧ IsLevyProcess Y Q ∧
        (∀ (t : ℝ≥0) (ξ : ℝ),
          charFun (Q.map (Y t)) ξ =
            Complex.exp ((((t : ℝ) : ℂ)) *
              (Complex.I * (((-a) * ξ : ℝ) : ℂ) +
                ∫ x, ProbabilityTheory.levyCompensatedIntegrand ξ x ∂levyMeasure))) ∧
        (∀ᵐ ω ∂Q, ∀ T : ℝ≥0,
          Summable (fun s : Set.Ioc (0 : ℝ≥0) T =>
            |Y (s : ℝ≥0) ω - leftLim (fun u : ℝ≥0 => Y u ω) (s : ℝ≥0)|) ∧
          Y T ω = d * (T : ℝ) +
            ∑' s : Set.Ioc (0 : ℝ≥0) T,
              (Y (s : ℝ≥0) ω - leftLim (fun u : ℝ≥0 => Y u ω) (s : ℝ≥0))) := by
  haveI := hlevyMeasure.sigmaFinite
  obtain ⟨A, mA, M, K, Z, hprob, hd⟩ :=
    ProbabilityTheory.exists_isPoissonPointFamily ((volume : Measure ℝ).prod levyMeasure)
  letI : MeasurableSpace A := mA
  letI : IsProbabilityMeasure M := hprob
  let J := ProbabilityTheory.levyJumpPath hd hlevyMeasure (-a)
  refine ⟨A, mA, M, J, -a - ∫ x in Set.Ioo (-1 : ℝ) 1, x ∂levyMeasure,
    hprob, ProbabilityTheory.isLevyProcess_levyJumpPath hd hlevyMeasure (-a), ?_, ?_⟩
  · intro t ξ
    have hChar := ProbabilityTheory.charFun_map_levyJumpPath hd hlevyMeasure (-a) t ξ
    rw [ProbabilityTheory.LevyKhintchineTriple.exponent_def] at hChar
    simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_mul, zero_div, sub_zero] at hChar
    convert hChar using 1 <;> congr 1 <;> push_cast <;> ring
  · exact Kyprianou.Ch02.levyPoissonPathFiniteVariationResidualV1
      M levyMeasure K Z hd hlevyMeasure (-a) hfin
