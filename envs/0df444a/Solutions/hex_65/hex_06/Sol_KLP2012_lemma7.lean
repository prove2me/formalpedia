-- Prove2me | solution 1 for KLP2012.lemma7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:07:43.988854+00:00
-- url     : https://prove2.me/submissions/624f44f3-9f55-4927-b829-544156022ece

import Mathlib
import Theorems.hex_47.hex_50.Thm_KLP2012_Bridges_derivativeBelowCandidate
import Theorems.hex_e9.hex_5f.Thm_KLP2012_Bridges_zeroCandidateDerivative
import Theorems.hex_31.hex_b7.Thm_KLP2012_Bridges_positiveCandidateDerivative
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
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    derivativeCondition b (refractionValue Wtilde W q δ φ b) := by 
  refine ⟨KLP2012.Bridges.derivativeBelowCandidate X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha b hb,?_⟩
  rcases eq_or_lt_of_le hb.1.1 with h | h
  · subst b
    exact KLP2012.Bridges.zeroCandidateDerivative X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha hb
  · exact KLP2012.Bridges.positiveCandidateDerivative X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha b hb h
