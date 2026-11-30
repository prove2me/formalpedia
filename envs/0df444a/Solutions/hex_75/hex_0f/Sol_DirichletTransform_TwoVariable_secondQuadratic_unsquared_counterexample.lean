-- Prove2me | solution 1 for DirichletTransform.TwoVariable.secondQuadratic_unsquared_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:11:04.841784+00:00
-- url     : https://prove2.me/submissions/e610d6cd-3a7a-411e-aa6c-cb383b6bf5ac

module
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution :
    (ascPochhammer ℂ 1).eval (1 - 2 * 1 - 2 * 1) *
        carlsonRPolynomialNumerator₂ 1 1 1 (2 ^ 2) (0 ^ 2) ≠
      (ascPochhammer ℂ 1).eval 1 *
        carlsonRPolynomialNumerator₂ 1 (1 / 2 - 1 - 1) (1 / 2 - 1 - 1)
          (2 + 0) (2 - 0) := by
  norm_num [carlsonRPolynomialNumerator₂, Finset.Nat.antidiagonal_succ]
end DirichletTransform.TwoVariable
