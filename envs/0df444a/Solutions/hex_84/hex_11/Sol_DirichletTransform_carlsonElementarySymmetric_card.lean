-- Prove2me | solution 1 for DirichletTransform.carlsonElementarySymmetric_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:58.852956+00:00
-- url     : https://prove2.me/submissions/e3f694d9-0e7f-4e59-b450-b062aa2eef52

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
theorem _root_.solution (z : ι → ℂ) :
    carlsonElementarySymmetric (Fintype.card ι) z = ∏ i, z i := by
  simp [carlsonElementarySymmetric, MvPolynomial.esymm,
    ← Finset.card_univ, Finset.powersetCard_self]
end DirichletTransform
