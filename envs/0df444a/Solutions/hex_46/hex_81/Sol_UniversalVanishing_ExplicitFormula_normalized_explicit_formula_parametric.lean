-- Prove2me | solution 1 for UniversalVanishing.ExplicitFormula.normalized_explicit_formula_parametric
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:36:58.222988+00:00
-- url     : https://prove2.me/submissions/e546c2d7-8fda-4b0e-980f-ac6f5045c21b

import Definitions.hex_61.hex_df.Def_UniversalVanishing_ExplicitFormulaWitness_Defs

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev
open UniversalVanishing.ExplicitFormula

theorem solution
    {x : ℝ} (hx : 1 < x) (hE4 : UniversalVanishing.ExplicitFormula.E4Witness) :
    normalizedPsi x = (x : ℂ) + (Classical.choose hE4) x -
      (Real.log (2 * Real.pi) : ℂ) -
      (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ) := by
  exact (Classical.choose_spec hE4).2 x hx
