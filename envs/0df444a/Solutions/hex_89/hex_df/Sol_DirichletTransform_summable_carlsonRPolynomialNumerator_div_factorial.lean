-- Prove2me | solution 1 for DirichletTransform.summable_carlsonRPolynomialNumerator_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:16.032215+00:00
-- url     : https://prove2.me/submissions/cdb29670-28d6-4654-8bbe-f2352cfa6ed3

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Theorems.hex_f2.hex_3a.Thm_DirichletTransform_hasSum_carlsonRPolynomialNumerator_div_factorial

set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) (t : ℂ)
    (ht : ∀ i, ‖t * z i‖ < 1) :
    Summable (fun n : ℕ =>
      carlsonRPolynomialNumerator n b z / (n.factorial : ℂ) * t ^ n) :=
  (hasSum_carlsonRPolynomialNumerator_div_factorial b z t ht).summable
end DirichletTransform
