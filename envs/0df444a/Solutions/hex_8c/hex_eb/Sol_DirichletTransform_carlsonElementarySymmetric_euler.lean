-- Prove2me | solution 1 for DirichletTransform.carlsonElementarySymmetric_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:35.643663+00:00
-- url     : https://prove2.me/submissions/6ac5d034-3c61-468f-81cf-aadf924459d1

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ) :
    ∑ i, z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z =
      n * carlsonElementarySymmetric n z := by
  have hhom : (MvPolynomial.esymm ι ℂ n).IsHomogeneous n := by
    unfold MvPolynomial.esymm
    apply MvPolynomial.IsHomogeneous.sum
    intro s hs
    have H := MvPolynomial.IsHomogeneous.prod s (fun i => MvPolynomial.X i) (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
    simpa [(Finset.mem_powersetCard.mp hs).2] using H
  have H := congrArg (MvPolynomial.eval z) hhom.sum_X_mul_pderiv
  simpa [carlsonElementarySymmetric, nsmul_eq_mul] using H
end DirichletTransform
