-- Prove2me | solution 1 for Noba2018.Periodic.pickReductionFromBernstein
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:48:55.14603+00:00
-- url     : https://prove2.me/submissions/37688947-331c-47d5-b7b6-35225ac1d204

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_df.hex_17.Thm_Noba2018_Periodic_levyDensityExponentReduced
import Theorems.hex_57.hex_28.Thm_Noba2018_Periodic_bernsteinCompensatedTransform
import Theorems.hex_ba.hex_c4.Thm_Noba2018_Periodic_pickFiniteWeightedMeasure

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The actual positive-root Lévy divided difference equals the finite
weighted Bernstein Pick quotient, with the original drift already cancelled. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π)
    (η : Measure ℝ) [SFinite η] (hη : ∀ᵐ t ∂η, 0 < t)
    (hI : ∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η)
    (hRep : ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η)
    (a : ℝ) (ha : 0 < a) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      ∀ s > 0, s ≠ a → (L.ψ s-L.ψ a)/(s-a) =
        L.ψ a/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ := by
  have hre := (levyDensityExponentReduced L π hπ a ha).2
  have hB (s : ℝ) (hs : 0 < s) (hsa : s ≠ a) :=
    bernsteinCompensatedTransform η hη π hπ.2.1 hI hRep a s ha hs hsa (hre s hs hsa).1
  have hs : 1 ≤ a+1 := by linarith
  have hs' : 0 < a+1 := zero_lt_one.trans_le hs
  have hsa : a+1 ≠ a := by linarith
  obtain ⟨μ,hμF,hμA,hμI⟩ := pickFiniteWeightedMeasure η hη a (a+1) ha hs (hB _ hs' hsa).1
  refine ⟨μ,hμF,hμA,?_⟩
  intro s hs hsa
  rw [(hre s hs hsa).2,(hB s hs hsa).2, ← hμI s hs]

