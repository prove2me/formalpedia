-- Prove2me | solution 1 for RefractedLevy2010.theorem6_down
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:21:11.850379+00:00
-- url     : https://prove2.me/submissions/0347cece-9dd1-47d0-9ccd-a622648ab1bc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f4.hex_91.Thm_RefractedLevy2010_Bridges_lowerDensityFromBandExhaustion
import Theorems.hex_1d.hex_c2.Thm_RefractedLevy2010_theorem6_band
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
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
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    HasDensity P U q (lower U 0) (downDensity W V δ b r x) := by
  obtain ⟨W',V',p,r',hW',hV',hp,hr',hRoots⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
  exact Bridges.lowerDensityFromBandExhaustion X δ b x q hδ hb hx hq W V hW hV p r hp hr U hU
    (fun a ha hxa hba => RefractedLevy2010.theorem6_band X hcomplete δ hδ b x U hU q hq.le W V hW hV a ha hx hxa hb hba)
