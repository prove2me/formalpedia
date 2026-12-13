-- Prove2me | solution 1 for KLP2012.lemma4_killed_payoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:08:18.919383+00:00
-- url     : https://prove2.me/submissions/07726986-2bc8-42b8-8901-2a29f64e9dfa

import Mathlib
import Theorems.hex_d1.hex_e6.Thm_KLP2012_Bridges_verificationFromShiftedBudget
import Theorems.hex_92.hex_46.Thm_KLP2012_Bridges_shiftedRateVerificationBudget
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ (fun z : ℝ => if z < 0 then 0 else v z)) :
    ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x := by 
  have hC : ContinuousOn v (Ioi 0) := by
    by_cases hB : X.BoundedVariation
    · exact (hsmooth.1 hB).continuousOn
    · exact (hsmooth.2 hB).continuousOn
  exact KLP2012.Bridges.verificationFromShiftedBudget X δ q ell hEll v hvalue hzero hC
    (KLP2012.Bridges.shiftedRateVerificationBudget X hX δ hδ q hq ell hEll v hvalue hsmooth hzero hHJB)
