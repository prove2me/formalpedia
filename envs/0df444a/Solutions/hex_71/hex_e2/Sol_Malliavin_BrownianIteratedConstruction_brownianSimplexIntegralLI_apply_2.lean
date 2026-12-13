-- Prove2me | solution 2 for Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:26.082591+00:00
-- url     : https://prove2.me/submissions/429ad8c2-d935-44f5-a161-5e7be54a5f71

import Mathlib
import Definitions.hex_9e.hex_83.Def_Malliavin_BrownianChaosTotality
import Definitions.hex_f2.hex_2f.Def_Malliavin_BrownianChaosHilbertSum
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [CompleteSpace W] [BorelSpace W]
theorem solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    (n : ℕ) (f : IteratedIntegralConstruction.SimplexKernel (n + 1)) :
    brownianSimplexIntegralLI hB hsm n f = simplexIntegral hB (n + 1) f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold brownianSimplexIntegralLI; try unfold simplexIntegral; first | fun_prop | continuity | measurability | simp_all | aesop)
