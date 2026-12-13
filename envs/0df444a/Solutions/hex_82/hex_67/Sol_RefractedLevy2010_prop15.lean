-- Prove2me | solution 1 for RefractedLevy2010.prop15
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:27:28.504138+00:00
-- url     : https://prove2.me/submissions/7a32219d-b264-4fd9-bd02-ec69f79c80fa

import Theorems.hex_49.hex_5d.Thm_RefractedLevy2010_Bridges_atomFreeStrongLimitEquation
import Theorems.hex_01.hex_13.Thm_RefractedLevy2010_Bridges_adaptedOfRefractedEquation
import Theorems.hex_37.hex_4c.Thm_RefractedLevy2010_Bridges_pathwiseUniqueness
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U)
    (hatom : NoOccupationAtom P U b) :
    IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω := by
  have heq := RefractedLevy2010.Bridges.atomFreeStrongLimitEquation X hcomplete
    δ hδ 𝓕n Xn happrox b x Un hUn U hregular hlimit hatom
  have ha := RefractedLevy2010.Bridges.adaptedOfRefractedEquation X hcomplete δ b x
    hδ.1.le U hregular heq
  have hU : IsSolution X δ b x U := ⟨ha, hregular, heq⟩
  exact ⟨hU, fun V hV =>
    RefractedLevy2010.Bridges.pathwiseUniqueness X δ hδ.1.le b x U V hU hV⟩
