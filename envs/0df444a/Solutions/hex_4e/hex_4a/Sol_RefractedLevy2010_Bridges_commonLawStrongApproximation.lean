-- Prove2me | solution 1 for RefractedLevy2010.Bridges.commonLawStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:49.691252+00:00
-- url     : https://prove2.me/submissions/8c73847d-804b-4d9e-a0e5-e01685de6603

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c6.hex_0e.Thm_RefractedLevy2010_Bridges_rawCompoundStrongApproximation
import Theorems.hex_03.hex_84.Thm_RefractedLevy2010_Bridges_completeCommonApproximation

open MeasureTheory ProbabilityTheory AvramDividend.Classical RefractedLevy2010
open scoped NNReal

universe u
theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0 < δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢)
      (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      𝒢.IsRightContinuous ∧ (∀ n,(𝒢n n).IsRightContinuous) ∧
      (∀ A : Set Ω',Q A=0 → MeasurableSet[𝒢 0] A) ∧
      (∀ n (A : Set Ω'),Q A=0 → MeasurableSet[𝒢n n 0] A) ∧
      ¬ Y.BoundedVariation ∧ X.ψ = Y.ψ ∧
      IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q ∧
      StrongApprox Y Yn δ := by
  obtain ⟨Ω₀,m₀,P₀,F,Fn,Z,Zn,hZ,hψ,hLaw,hA⟩ :=
    Bridges.rawCompoundStrongApproximation X δ hδ hUBV
  letI := m₀
  obtain ⟨Ω',m',Q,G,Gn,Y,Yn,hG,hGn,hN,hNn,hY,hYψ,hYLaw,hApprox⟩ :=
    Bridges.completeCommonApproximation.{u} Z Zn δ hA hZ
  exact ⟨Ω',m',Q,G,Gn,Y,Yn,hG,hGn,hN,hNn,hY,hψ.trans hYψ,hLaw.trans hYLaw,hApprox⟩
