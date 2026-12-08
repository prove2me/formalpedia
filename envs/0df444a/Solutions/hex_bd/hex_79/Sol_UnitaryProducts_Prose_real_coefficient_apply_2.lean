-- Prove2me | solution 2 for UnitaryProducts.Prose.real_coefficient_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:34:28.726519+00:00
-- url     : https://prove2.me/submissions/d1a51a2d-f321-4182-840e-ae95f114d54b

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem solution (G X : 𝕄) :
    ContinuousLinearMap.mul ℝ 𝕄 (-I • G) X = -I • (G * X) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ContinuousLinearMap.mul; first | rfl | simp_all | ring | omega | grind | aesop)
