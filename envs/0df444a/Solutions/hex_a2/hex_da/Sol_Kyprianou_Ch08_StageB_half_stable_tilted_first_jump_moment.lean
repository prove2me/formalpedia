-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_tilted_first_jump_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:08.054798+00:00
-- url     : https://prove2.me/submissions/57e4373b-b9d4-4116-a737-499c981d702c

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_3d.hex_51.Thm_Kyprianou_Ch08_StageB_bv_tilted_negative_jump_first_moment_at_two
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Evaluate the first moment of the negative Lévy measure tilted by two
when the bounded-variation exponent is the half-stable difference exponent. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (A : SpectrallyNegativeLevy P F)
    (hBV : A.BoundedVariation) (hd : A.drift = 1)
    (hE : ∀ β : ℝ, 0 ≤ β → A.ψ β = β - Real.sqrt (2 * β)) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂A.ν) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  have hLarge : A.ν (Iic (-1 : ℝ)) < ⊤ := by
    calc
      _ = ∫⁻ _ in Iic (-1 : ℝ), (1 : ℝ≥0∞) ∂A.ν := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z ^ 2)) ∂A.ν := by
        rw [← lintegral_indicator measurableSet_Iic]
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ Iic (-1 : ℝ)
        · rw [Set.indicator_of_mem hz]
          have hz' : z ≤ -1 := hz
          have h : 1 ≤ z ^ 2 := by nlinarith
          change 1 ≤ ENNReal.ofReal (min 1 (z ^ 2))
          rw [min_eq_left h, ENNReal.ofReal_one]
        · simp [hz]
      _ < ⊤ := A.ν_integrable
  let f (β : ℝ) := β - Real.sqrt (2 * β)
  have hDer : HasDerivAt f (1 / 2 : ℝ) 2 := by
    have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul 2
    have hs := (Real.hasDerivAt_sqrt (show 2 * (2 : ℝ) ≠ 0 by norm_num)).comp 2 ha
    have hf := (hasDerivAt_id (2 : ℝ)).sub hs
    have hval : (1 : ℝ) - (1 / (2 * Real.sqrt (2 * 2))) * 2 = 1 / 2 := by norm_num
    change HasDerivAt (id - fun x : ℝ => Real.sqrt (2 * x)) (1 / 2 : ℝ) 2
    simpa only [hval, Function.comp_def] using hf
  have hm : HasDerivAt A.ψ (1 / 2 : ℝ) 2 := by
    apply hDer.congr_of_eventuallyEq
    filter_upwards [(Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with β hβ
    exact hE β (show 0 < β from hβ).le
  rw [bv_tilted_negative_jump_first_moment_at_two A hBV hLarge (1 / 2) hm, hd]
  norm_num
