-- Prove2me | solution 1 for RefractedLevy2010.theorem7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:55:17.825381+00:00
-- url     : https://prove2.me/submissions/2ac2b338-ad0b-4ac3-a4f3-5470d29de9db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_dd.hex_09.Thm_RefractedLevy2010_Bridges_creepingAsExitMinusJumps
import Theorems.hex_7c.hex_c2.Thm_RefractedLevy2010_Bridges_creepingKernelCancellation
import Theorems.hex_71.hex_c7.Thm_RefractedLevy2010_theorem5_down
import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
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
    exitValue P q (lower U 0)
      {ω | U (lower U 0 ω).toNNReal ω = 0} =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0) := by
  have hD := RefractedLevy2010.theorem6_down X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb
  rw [Bridges.creepingAsExitMinusJumps X δ b x hx U hU q hq.le _ hD,
    RefractedLevy2010.theorem5_down X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb]
  exact Bridges.creepingKernelCancellation X δ b x q hδ hq W V hW hV r hr hx hb
