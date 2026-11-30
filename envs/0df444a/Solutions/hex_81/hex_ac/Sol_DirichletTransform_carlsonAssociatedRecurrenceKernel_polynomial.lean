-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceKernel_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:41.980386+00:00
-- url     : https://prove2.me/submissions/08e0c0cb-77c1-48e0-9eaf-e3c7ea6daa6d

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Theorems.hex_d8.hex_b8.Thm_DirichletTransform_carlsonElementarySymmetric_generating_polynomial
public import Theorems.hex_8c.hex_eb.Thm_DirichletTransform_carlsonElementarySymmetric_euler
public import Theorems.hex_66.hex_9a.Thm_DirichletTransform_carlsonElementarySymmetric_generating_pderiv

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (a w : ℂ) (b z : ι → ℂ) :
    a * (∏ i, (1 + w * z i)) + w *
        ∑ i, (1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + w * z j) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), w ^ n *
        ((a + n) * carlsonElementarySymmetric n z -
          ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) := by
  have hg : (∏ i, (1 + w * z i)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), w ^ n * carlsonElementarySymmetric n z := by
    simpa [carlsonElementarySymmetric] using
      congrArg (MvPolynomial.eval z) (carlsonElementarySymmetric_generating_polynomial (ι := ι) w)
  have hd (i : ι) : w * ((1 - b i) * z i *
      ∏ j ∈ Finset.univ.erase i, (1 + w * z j)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), w ^ n * ((1 - b i) * z i *
        (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) := by
    rw [show w * ((1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + w * z j)) =
      ((1 - b i) * z i) * (w * ∏ j ∈ Finset.univ.erase i, (1 + w * z j)) by ring,
      carlsonElementarySymmetric_generating_pderiv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hg, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hd]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum]
  have he : (∑ i, (1 - b i) * z i *
      (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) =
      n * carlsonElementarySymmetric n z -
        ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [carlsonElementarySymmetric_euler]
  rw [he]
  ring
end DirichletTransform
