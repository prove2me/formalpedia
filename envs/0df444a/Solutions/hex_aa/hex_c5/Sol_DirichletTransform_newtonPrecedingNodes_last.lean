-- Prove2me | solution 1 for DirichletTransform.newtonPrecedingNodes_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:49:50.327135+00:00
-- url     : https://prove2.me/submissions/25aeb684-44ef-4ed2-b80e-a321e9fe081b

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
theorem _root_.solution (z : Fin (p + 1) → ℂ) :
    newtonPrecedingNodes z (Fin.last p) = Fin.init z := by
  rfl
end DirichletTransform
