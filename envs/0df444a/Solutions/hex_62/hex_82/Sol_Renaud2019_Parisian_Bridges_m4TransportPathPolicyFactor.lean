-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4TransportPathPolicyFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:51:17.118123+00:00
-- url     : https://prove2.me/submissions/6b009cd2-ec75-4c61-80d5-72fa245b5284

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- A chosen path-measurable grid policy may be transported to a stopped
time. This equality is used only for the lower bound (chosen policy), not
for a generic admissible policy with arbitrary original stopped history. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0))) (d : Ω → ℝ≥0∞)
    (hd : Measurable[hS.measurableSpace] d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ ω, d ω * G (fun u => L.X (s ω+u) ω-L.X (s ω) ω) ∂P) =
      (∫⁻ ω, d ω ∂P)*(∫⁻ ω, G (fun u => L.X u ω) ∂P) := by
  let G' : Unit × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun z => G z.2
  calc
    _ = ∫⁻ ω, d ω * (∫⁻ ξ, G (fun u => L.X u ξ) ∂P) ∂P :=
      Bridges.m4FiniteStoppingWeightedTransition L s hS d hd (fun _ => ())
        measurable_const G' (hg.comp measurable_snd)
    _ = _ := lintegral_mul_const _ (hd.mono hS.measurableSpace_le le_rfl)
