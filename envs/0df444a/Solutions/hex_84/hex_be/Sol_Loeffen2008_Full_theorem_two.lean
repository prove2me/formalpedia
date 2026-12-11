-- Prove2me | solution 1 for Loeffen2008.Full.theorem_two
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:19:19.412769+00:00
-- url     : https://prove2.me/submissions/64e5e459-65d0-477f-aa1e-ac893370cffe

import Theorems.hex_bc.hex_3e.Thm_Loeffen2008_Full_lemma_five
import Theorems.hex_1a.hex_11.Thm_Loeffen2008_Bridges_generatorBoundOfMonotoneScaleDerivative
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    ((ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) →
      IsGreatest S a ∧ (MonotoneOn (scaleDeriv W) (Ici a) → (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) := by
  dsimp only
  intro hreg
  have H := Loeffen2008.Full.lemma_five X hX hcomplete q hq W hW hreg
  dsimp only at H
  refine ⟨H.1, ?_⟩
  intro hmono
  exact H.2 (Loeffen2008.Bridges.generatorBoundOfMonotoneScaleDerivative X hX
    hcomplete q hq W hW hreg H.1 hmono)
