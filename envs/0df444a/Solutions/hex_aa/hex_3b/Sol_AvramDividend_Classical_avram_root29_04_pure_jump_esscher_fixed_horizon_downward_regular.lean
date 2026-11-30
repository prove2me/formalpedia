-- Prove2me | solution 1 for AvramDividend.Classical.avram_root29_04_pure_jump_esscher_fixed_horizon_downward_regular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-29T08:07:32.213534+00:00
-- url     : https://prove2.me/submissions/bf975581-6820-4fd3-aee1-c19a60368a3c

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b1.hex_2c.Thm_AvramDividend_Classical_ae_rogozin_slopes_of_infinite_small_jumps
import Theorems.hex_b2.hex_e6.Thm_AvramDividend_Classical_ae_negative_near_zero_of_ae_rogozin_negative_slopes
import Theorems.hex_5b.hex_4f.Thm_AvramDividend_Classical_ae_negative_near_zero_of_absolutelyContinuous

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- Genuine finite-clock Esscher weighted law inherits immediate negative
oscillation from the infinite-small-jump original Lévy law. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hvar : (∫⁻ y in Ioo (-1 : ℝ) 0,
      ENNReal.ofReal |y| ∂X.ν) = ⊤)
    (θ : ℝ) (hθ : 0 ≤ θ) (T : ℝ≥0) :
    ∀ᵐ ω ∂(P.withDensity (fun ω : Ω =>
      ENNReal.ofReal (Real.exp
        (θ * X.X T ω - (T : ℝ) * X.ψ θ)))),
      ∀ ε : ℝ≥0, 0 < ε →
        ∃ t : ℝ≥0, t < ε ∧ X.X t ω < 0 := by
  have hSlope := ae_rogozin_slopes_of_infinite_small_jumps X hvar
  have hReg : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      ∃ t : ℝ≥0, t < ε ∧ X.X t ω < 0 :=
    ae_negative_near_zero_of_ae_rogozin_negative_slopes X hSlope
  exact ae_negative_near_zero_of_absolutelyContinuous
    P
    (P.withDensity (fun ω : Ω =>
      ENNReal.ofReal (Real.exp
        (θ * X.X T ω - (T : ℝ) * X.ψ θ))))
    X.X (withDensity_absolutelyContinuous P _) hReg
