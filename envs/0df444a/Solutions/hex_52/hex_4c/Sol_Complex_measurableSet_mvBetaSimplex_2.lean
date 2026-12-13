-- Prove2me | solution 2 for Complex.measurableSet_mvBetaSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.607296+00:00
-- url     : https://prove2.me/submissions/c5845404-6193-468e-b2c6-2f2b8d31cacb

module
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_47.hex_64.Def_Dirichlet_Beta_Complex_Integral
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
open MeasureTheory MeasurableEquiv
theorem solution (n : ℕ) : MeasurableSet (mvBetaSimplex n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mvBetaSimplex; first | fun_prop | continuity | measurability | simp_all | aesop)
