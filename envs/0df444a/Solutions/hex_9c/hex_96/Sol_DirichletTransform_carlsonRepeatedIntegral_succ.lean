-- Prove2me | solution 1 for DirichletTransform.carlsonRepeatedIntegral_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:02:17.118631+00:00
-- url     : https://prove2.me/submissions/79f67978-113b-49a8-93c7-089dd1d64b00

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (a : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    carlsonRepeatedIntegral (n + 1) a f x =
      carlsonSegmentIntegral a x (carlsonRepeatedIntegral n a f) := rfl
end DirichletTransform
