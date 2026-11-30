-- Prove2me | solution 1 for DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:51:18.101897+00:00
-- url     : https://prove2.me/submissions/6b924a01-fd0a-4274-aea1-1723a851de86

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_ff.hex_00.Thm_DirichletTransform_carlsonAssociatedRecurrenceResidual_eq_zero

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    (a : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
        carlsonRIntegral (-a - n) b z = 0 := by
  have hzero := carlsonAssociatedRecurrenceResidual_eq_zero a hb hz
  unfold carlsonRIntegral
  calc
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
          (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
            (Gamma (∑ i, b i) * regCarlsonRIntegral (-a - n) b z) =
        Gamma (∑ i, b i) * ∑ n ∈ Finset.range (Fintype.card ι + 1),
          (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
            regCarlsonRIntegral (-a - n) b z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Gamma (∑ i, b i) * carlsonAssociatedRecurrenceResidual a b z := rfl
    _ = 0 := by rw [hzero, mul_zero]
end DirichletTransform
