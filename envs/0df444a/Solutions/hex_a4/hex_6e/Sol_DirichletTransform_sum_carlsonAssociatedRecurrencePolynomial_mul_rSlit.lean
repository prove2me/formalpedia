-- Prove2me | solution 1 for DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:58:10.089481+00:00
-- url     : https://prove2.me/submissions/f7eedab6-9c7c-430e-a3b4-507b2e4f65f8

module
public import Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Theorems.hex_a3.hex_1c.Thm_DirichletTransform_polynomial_relation_regCarlsonRSlit_of_right
public import Theorems.hex_0c.hex_95.Thm_DirichletTransform_sum_carlsonAssociatedRecurrencePolynomial_mul_rContinued


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
        regCarlsonRSlit (-a - n) b z = 0 :=
  polynomial_relation_regCarlsonRSlit_of_right _ _ _ _
    (fun _ hw => sum_carlsonAssociatedRecurrencePolynomial_mul_rContinued a b hw) hz
end DirichletTransform
