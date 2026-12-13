-- Prove2me | solution 1 for RefractedLevy2010.theorem4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:51:57.073271+00:00
-- url     : https://prove2.me/submissions/a947b09f-5c77-422b-a5b4-f27e9fb05a23
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f7.hex_53.Thm_RefractedLevy2010_Bridges_bvTwoSidedUpperExit
import Theorems.hex_1c.hex_a8.Thm_RefractedLevy2010_Bridges_theorem4UBVUpper
import Theorems.hex_3f.hex_42.Thm_RefractedLevy2010_Bridges_theorem4Lower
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
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 ∧
    exitValue P q (lower U 0) {ω | lower U 0 ω < upper U a ω} =
      z W V q δ b x - z W V q δ b a / w W V δ b a 0 * w W V δ b x 0 := by
  constructor
  · by_cases hBV : X.BoundedVariation
    · exact Bridges.bvTwoSidedUpperExit X hcomplete δ b q a x hδ hBV hq ha hx hxa hb hba W V hW hV U hU
    · exact Bridges.theorem4UBVUpper X hcomplete δ hδ b x U hU q hq W V hW hV a ha hx hxa hb hba hBV
  · exact Bridges.theorem4Lower X hcomplete δ hδ b x U hU q hq W V hW hV a ha hx hxa hb hba
