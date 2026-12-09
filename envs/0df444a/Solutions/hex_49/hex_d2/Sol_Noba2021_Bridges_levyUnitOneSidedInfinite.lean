-- Prove2me | solution 1 for Noba2021.Bridges.levyUnitOneSidedInfinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:32.502717+00:00
-- url     : https://prove2.me/submissions/b6f3fb73-38ef-4c92-a14e-1b6c2414bb00

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_9d.hex_fc.Thm_Noba2021_Bridges_levyTailConvolutionFactor
import Theorems.hex_52.hex_e7.Thm_Noba2021_Bridges_convolutionInfiniteOneSidedMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal MeasureTheory
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (S : Set ℝ) (s : ℝ) (hS : MeasurableSet S) (hTail : ∀ z ∈ S, 1 ≤ |z|)
    (h : (∫⁻ z in S, ENNReal.ofReal (s*z) ∂M.ν) = ⊤) :
    (∫⁻ ω, ENNReal.ofReal (s*M.X 1 ω) ∂P) = ⊤ := by
  obtain ⟨C,D,hC,hD,hdom,he⟩ := Noba2021.Bridges.levyTailConvolutionFactor M S hS hTail
  letI : IsProbabilityMeasure C := hC
  letI : IsProbabilityMeasure D := hD
  let f (z : ℝ) := ENNReal.ofReal (s*z)
  have hf : Measurable f := by unfold f; fun_prop
  have hh : (∫⁻ z, f z ∂C) = ⊤ := by
    apply top_le_iff.mp
    have H := lintegral_mono' hdom (show f ≤ f from le_rfl)
    rw [lintegral_smul_measure] at H
    change ENNReal.ofReal (Real.exp (-(M.ν S).toReal)) *
      (∫⁻ z in S, ENNReal.ofReal (s*z) ∂M.ν) ≤ _ at H
    rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at H
    exact H
  have H := Noba2021.Bridges.convolutionInfiniteOneSidedMoment C D s hh
  change (∫⁻ z, f z ∂(C ∗ D)) = ⊤ at H
  rw [← he,lintegral_map hf ((M.adapted 1).mono (F.le 1) le_rfl)] at H
  exact H
